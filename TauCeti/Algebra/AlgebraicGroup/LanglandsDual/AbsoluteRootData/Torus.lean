/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.AbsoluteRootData.Borel
import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.Semilinear
import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.WeylConjugacy
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Changing the embedding of a geometric torus

A choice of embedding of the algebraic closure gives a realization of
the chosen torus in the original group over the coefficient ring.
Changing the embedding amounts to a change of character coordinates
and a single inner conjugation. This applies to all torus points over
the coefficient ring, including transcendental points.
-/

public noncomputable section

open TauCeti.ReductiveCommHopfAlgCat
open CategoryTheory.Iso (geometricAction geometricAction_apply)
open MonoidHom (torusPointAction torusPointAction_apply)
open TauCeti.Pinning (borelPoints)
open WithConv Field
open scoped TensorProduct

namespace TauCeti.LanglandsDual.AbsoluteRootData

universe u v w z

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k}
  (A : AbsoluteRootData.{u, v, w, z} G) (σ : absoluteGaloisGroup k)

private theorem exists_transport_eval :
    ∃ g : WithConv (A.fiber.obj →ₐ[AlgebraicClosure k] AlgebraicClosure k),
      (∀ z, z ∈ borelPoints A.pinning ↔
        g * geometricAction A.fiber.identify σ z * g⁻¹ ∈ borelPoints A.pinning) ∧
      ∀ (a : G.obj.obj) (t : Multiplicative A.character →* (AlgebraicClosure k)ˣ),
      ∃ t' : Multiplicative A.character →* (AlgebraicClosure k)ˣ,
        (∀ x, (t' (.ofAdd x) : AlgebraicClosure k) =
          absoluteGaloisGroup.toAlgEquiv σ
            (t (.ofAdd ((A.galoisAction σ).val.weightEquiv.symm x)))) ∧
        absoluteGaloisGroup.toAlgEquiv σ
          ((A.model.torusPoints t).ofConv (A.fiber.identify.inv (1 ⊗ₜ[k] a))) =
          (A.model.torusPoints t').ofConv (HopfAlgebra.pointConjugationAlgHom g⁻¹
            (A.fiber.identify.inv (1 ⊗ₜ[k] a))) := by
  obtain ⟨g, hb, hg⟩ := A.compatible σ
  have hg := fun t ↦ (hg t).trans <|
    congrArg (fun a : Field.absoluteGaloisGroup k →* A.base.basedAut ↦
      A.model.torusPoints (torusPointAction a σ t)) A.galoisAction_def.symm
  refine ⟨g, hb, fun a t ↦
    ⟨torusPointAction A.galoisAction σ t, fun x ↦ ?_, ?_⟩⟩
  · exact torusPointAction_apply A.galoisAction σ t x
  · have h := HopfAlgebra.comp_pointConjugationAlgHom_self g⁻¹
      (A.model.torusPoints (torusPointAction A.galoisAction σ t))
    rw [← hg, inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right] at h
    rw [← geometricAction_apply A.fiber.identify σ (A.model.torusPoints t) a, ← h, hg]
    rfl

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The split torus in the original group at an embedding of the geometric base. -/
def torusAt (i : AlgebraicClosure k →ₐ[k] R) :
    (Multiplicative A.character →* Rˣ) →* WithConv (G.obj.obj →ₐ[k] R) :=
  letI : Algebra (AlgebraicClosure k) R := i.toAlgebra
  (A.fiber.modelEquiv.restrictPointsMulEquiv R).toMonoidHom.comp A.model.torusPoints

/-- First evaluate the split torus in the geometric model, then restrict to the
coordinates of the original group. -/
theorem torusAt_eq_restrict (i : AlgebraicClosure k →ₐ[k] R)
    (t : Multiplicative A.character →* Rˣ) :
    A.torusAt i t =
      letI : Algebra (AlgebraicClosure k) R := i.toAlgebra
      A.fiber.modelEquiv.restrictPointsMulEquiv R (A.model.torusPoints t) :=
  (rfl)

/-- Evaluation of a geometric torus point on a regular function over the ground field. -/
theorem torusAt_apply (i : AlgebraicClosure k →ₐ[k] R)
    (t : Multiplicative A.character →* Rˣ) (a : G.obj.obj) :
    (A.torusAt i t).ofConv a =
      letI : Algebra (AlgebraicClosure k) R := i.toAlgebra
      (A.model.torusPoints t).ofConv (A.fiber.modelEquiv (1 ⊗ₜ[k] a)) := by
  rw [torusAt_eq_restrict, BialgEquiv.restrictPointsMulEquiv_apply]

/-- The lattice coordinates are faithful over any coefficient algebra. -/
theorem torusAt_injective (i : AlgebraicClosure k →ₐ[k] R) :
    Function.Injective (A.torusAt i) := by
  let : Algebra (AlgebraicClosure k) R := i.toAlgebra
  exact (A.fiber.modelEquiv.restrictPointsMulEquiv R).injective.comp A.model.torusPoints_injective

/-- The torus and the Borel at an embedding form a pair. -/
theorem torusAt_mem_borelAt (i : AlgebraicClosure k →ₐ[k] R)
    (t : Multiplicative A.character →* Rˣ) : A.torusAt i t ∈ A.borelAt i := by
  let : Algebra (AlgebraicClosure k) R := i.toAlgebra
  rw [A.mem_borelAt_iff_restrict, torusAt_eq_restrict,
    MulEquiv.symm_apply_apply, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [A.model.torusPoints_apply, (A.pinning.torus.mem_definingIdeal x).mp
    (A.pinning.borel_le_torus hx), map_zero]

/-- One element simultaneously conjugates the Borel and every point of its
torus with the prescribed change of character coordinates. -/
theorem exists_conj_borelPairAt (i j : AlgebraicClosure k →ₐ[k] R)
    (hij : ∀ x, j (absoluteGaloisGroup.toAlgEquiv σ x) = i x) :
    ∃ g : WithConv (G.obj.obj →ₐ[k] R),
      (∀ x, x ∈ A.borelAt j ↔ g * x * g⁻¹ ∈ A.borelAt i) ∧
      ∀ t t' : Multiplicative A.character →* Rˣ,
        (∀ x, t' (.ofAdd x) = t (.ofAdd ((A.galoisAction σ).val.weightEquiv.symm x))) →
        g * A.torusAt j t' * g⁻¹ = A.torusAt i t := by
  obtain ⟨g, hb, hg⟩ := A.exists_transport_eval σ
  refine ⟨(A.fiber.mapPointAt j g)⁻¹, fun x ↦ ?_, fun t t' ht ↦ ?_⟩
  · rw [inv_inv, A.mem_borelAt_iff σ i j hij g hb, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul, mul_assoc, mul_inv_cancel, mul_one]
  let : Algebra (AlgebraicClosure k) R := j.toAlgebra
  let q := A.fiber.modelEquiv.restrictPointsMulEquiv R
  let u := AlgHom.mapValue (Algebra.ofId (AlgebraicClosure k) R) g⁻¹
  rw [← map_inv, GeometricModel.mapPointAt_eq_restrict]
  change q u * q (A.model.torusPoints t') * (q u)⁻¹ = A.torusAt i t
  rw [← map_inv, ← map_mul, ← map_mul, ← HopfAlgebra.comp_pointConjugationAlgHom]
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [BialgEquiv.restrictPointsMulEquiv_apply, torusAt_apply,
    GeometricModel.modelEquiv_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
  symm
  exact A.model.torusPoints_apply_of_semilinear (iR := i.toAlgebra)
    (iS := j.toAlgebra) (A.galoisAction σ).val.weightEquiv.symm
    (absoluteGaloisGroup.toAlgEquiv σ).toRingEquiv _ _ (hg a) (RingHom.id R)
    (fun x ↦ (hij x).symm)
    t t' fun x ↦ congrArg Units.val (ht x)

/-- Conjugating the whole geometric torus at a fixed embedding can only
change the identification of the character lattice by a Weyl element. -/
theorem exists_weyl_of_conj_torusAt [Nontrivial R] (i : AlgebraicClosure k →ₐ[k] R)
    (u : A.character ≃ₗ[ℤ] A.character) (g : WithConv (G.obj.obj →ₐ[k] R))
    (h : ∀ t : Multiplicative A.character →* Rˣ,
      g * A.torusAt i t * g⁻¹ =
        A.torusAt i (t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom)) :
    ∃ w : A.pairing.weylGroup, ∀ x, w.val.weightMap x = u x := by
  let : Algebra (AlgebraicClosure k) R := i.toAlgebra
  let e := A.fiber.modelEquiv.restrictPointsMulEquiv R
  refine A.model.exists_weylGroup_weightMap_eq_of_conj_torusPoints u (e.symm g)
    fun t ↦ e.injective ?_
  rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  exact h t

/-- Two conjugacies from the same labelled torus induce the same map on
weights up to the action of one Weyl element. -/
theorem exists_weyl_of_torusAt_eq [Nontrivial R] (i : AlgebraicClosure k →ₐ[k] R)
    {X : Type*} [AddCommGroup X] (e₁ e₂ : X ≃ₗ[ℤ] A.character)
    (g₁ g₂ : WithConv (G.obj.obj →ₐ[k] R))
    (f : (Multiplicative X →* Rˣ) → WithConv (G.obj.obj →ₐ[k] R))
    (h₁ : ∀ t, f (t.comp (AddEquiv.toMultiplicative e₁.toAddEquiv).toMonoidHom) =
      g₁ * A.torusAt i t * g₁⁻¹)
    (h₂ : ∀ t, f (t.comp (AddEquiv.toMultiplicative e₂.toAddEquiv).toMonoidHom) =
      g₂ * A.torusAt i t * g₂⁻¹) :
    ∃ w : A.pairing.weylGroup, ∀ x, w.val.weightMap (e₂ x) = e₁ x := by
  let u := e₂.symm.trans e₁
  suffices h : ∀ t, (g₂⁻¹ * g₁) * A.torusAt i t * (g₂⁻¹ * g₁)⁻¹ =
      A.torusAt i (t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom) by
    obtain ⟨w, hw⟩ := A.exists_weyl_of_conj_torusAt i u _ h
    exact ⟨w, fun x ↦ by rw [hw]; simp [u]⟩
  intro t
  let t' := t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom
  have ht : t'.comp (AddEquiv.toMultiplicative e₂.toAddEquiv).toMonoidHom =
      t.comp (AddEquiv.toMultiplicative e₁.toAddEquiv).toMonoidHom := by
    refine MonoidHom.ext fun x ↦ ?_
    change t (.ofAdd (e₁ (e₂.symm (e₂ x.toAdd)))) = t (.ofAdd (e₁ x.toAdd))
    rw [LinearEquiv.symm_apply_apply]
  have h := h₂ t'
  rw [ht, h₁] at h
  calc
    _ = g₂⁻¹ * (g₁ * A.torusAt i t * g₁⁻¹) * g₂ := by group
    _ = A.torusAt i t' := by rw [h]; group

end TauCeti.LanglandsDual.AbsoluteRootData
