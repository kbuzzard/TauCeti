/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Geometric
import TauCeti.Algebra.AlgebraicGroup.Pinning.UnipotentRadical

/-!
# Change of the geometric embedding for the pinned Borel

Suppose an element returns the geometric Borel to itself after a Galois
automorphism. Its image over a coefficient algebra conjugates the two
realizations of the Borel attached to the corresponding embeddings.

We test the transformation of the defining ideal on geometric points.
The Borel is reduced, so the comparison holds even on algebras with
nilpotents. No rational Borel is assumed.
-/

public noncomputable section

open TauCeti.ReductiveCommHopfAlgCat
open CategoryTheory.Iso (geometricAction geometricAction_apply)
open TauCeti.Pinning (borelPoints)
open WithConv Field
open scoped TensorProduct

namespace TauCeti

section Transport

variable {k K A H R : Type*} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Bialgebra k A] [CommRing H] [Bialgebra K H] (e : K ⊗[k] A ≃ₐc[K] H)
  (σ : K ≃ₐ[k] K) [CommRing R]

private def coordChange : H ≃+* H :=
  e.symm.toAlgEquiv.toRingEquiv.trans
    ((ScalarAut.toAlgAut σ.symm).toRingEquiv.trans e.toAlgEquiv.toRingEquiv)

private theorem coordChange_tmul (c : K) (a : A) :
    coordChange e σ (e (c ⊗ₜ[k] a)) = e (σ.symm c ⊗ₜ[k] a) := by
  simp [coordChange, ScalarAut.toAlgAut_tmul]

private theorem apply_coordChange (x y : H →+* R)
    (hc : ∀ c, y (algebraMap K H c) = x (algebraMap K H (σ.symm c)))
    (ha : ∀ a, y (e (1 ⊗ₜ[k] a)) = x (e (1 ⊗ₜ[k] a))) (u : H) :
    y u = x (coordChange e σ u) := by
  obtain ⟨v, rfl⟩ := EquivLike.surjective e u
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul c a =>
    rw [coordChange_tmul, TensorProduct.tmul_eq_smul_one_tmul,
      TensorProduct.tmul_eq_smul_one_tmul (σ.symm c)]
    simp only [map_smul]
    simp only [Algebra.smul_def, map_mul, hc, ha]

private theorem le_ker_iff_of_equiv [Algebra.FiniteType K H] [IsAlgClosed K]
    (I : Ideal H) (hI : I.IsRadical) (t : H ≃+* H) (q : (H →ₐ[K] K) ≃ (H →ₐ[K] K)) (σ : K ≃ₐ[k] K)
    (he : ∀ z a, q z a = σ (z (t a)))
    (hq : ∀ z, I ≤ RingHom.ker z.toRingHom ↔ I ≤ RingHom.ker (q z).toRingHom)
    (x y : H →+* R) (h : ∀ a, y a = x (t a)) :
    I ≤ RingHom.ker x ↔ I ≤ RingHom.ker y := by
  have ht (a : H) : a ∈ I ↔ t a ∈ I := by
    rw [← hI.radical]
    rw [mem_radical_iff_forall_algHom_apply_eq_zero (k := K) (K := K),
      mem_radical_iff_forall_algHom_apply_eq_zero (k := K) (K := K)]
    conv_lhs => rw [q.surjective.forall]
    refine forall_congr' fun z ↦ ?_
    rw [he, map_eq_zero_iff _ σ.injective]
    exact imp_congr (hq z).symm Iff.rfl
  constructor
  · intro hx a ha
    exact RingHom.mem_ker.mpr ((h a).trans (RingHom.mem_ker.mp (hx ((ht a).mp ha))))
  · intro hy a ha
    obtain ⟨b, rfl⟩ := t.surjective a
    exact RingHom.mem_ker.mpr ((h b).symm.trans (RingHom.mem_ker.mp (hy ((ht b).mpr ha))))

variable [Algebra k R]

private def pointAt (i : K →ₐ[k] R) (x : WithConv (A →ₐ[k] R)) : H →+* R :=
  let : Algebra K R := i.toAlgebra
  ((e.restrictPointsMulEquiv R).symm x).ofConv.toRingHom

private theorem pointAt_apply (i : K →ₐ[k] R) (x : WithConv (A →ₐ[k] R)) (a : A) :
    pointAt e i x (e (1 ⊗ₜ[k] a)) = x.ofConv a := by
  let : Algebra K R := i.toAlgebra
  -- The underlying ring homomorphism evaluates the point over the scalar structure from i.
  change ((e.restrictPointsMulEquiv R).symm x).ofConv _ = _
  rw [BialgEquiv.restrictPointsMulEquiv_symm_apply_tmul, one_smul]

private theorem pointAt_algebraMap (i : K →ₐ[k] R) (x : WithConv (A →ₐ[k] R)) (c : K) :
    pointAt e i x (algebraMap K H c) = i c := by
  let : Algebra K R := i.toAlgebra
  exact ((e.restrictPointsMulEquiv R).symm x).ofConv.commutes c

private theorem pointAt_coordChange (i j : K →ₐ[k] R)
    (hij : ∀ c, j (σ c) = i c) (x : WithConv (A →ₐ[k] R)) (u : H) :
    pointAt e j x u = pointAt e i x (coordChange e σ u) := by
  apply apply_coordChange
  · intro c
    rw [pointAt_algebraMap, pointAt_algebraMap, ← hij, σ.apply_symm_apply]
  · intro a
    rw [pointAt_apply, pointAt_apply]

end Transport

universe u v w z

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k}

local notation "C" => AlgebraicClosure k

namespace ReductiveCommHopfAlgCat.GeometricModel

variable (M : GeometricModel G) (σ : absoluteGaloisGroup k)

/-- The coordinates of the chosen geometric model over the algebraic closure. -/
abbrev modelEquiv : C ⊗[k] G.obj.obj ≃ₐc[C] M.obj :=
  _root_.CommHopfAlgCat.ofIso M.identify.symm

theorem modelEquiv_apply (x : C ⊗[k] G.obj.obj) :
    M.modelEquiv x = M.identify.inv x :=
  _root_.CommHopfAlgCat.ofIso_apply M.identify.symm _

private theorem apply_geometricAction (x : WithConv (M.obj →ₐ[C] C)) (u : M.obj) :
    (geometricAction M.identify σ x).ofConv u =
      absoluteGaloisGroup.toAlgEquiv σ
        (x.ofConv (coordChange M.modelEquiv (absoluteGaloisGroup.toAlgEquiv σ) u)) := by
  let τ := absoluteGaloisGroup.toAlgEquiv σ
  refine apply_coordChange M.modelEquiv τ (τ.toRingHom.comp x.ofConv.toRingHom)
    (geometricAction M.identify σ x).ofConv.toRingHom ?_ ?_ u
  · intro c
    -- Evaluate the composite ring homomorphism on the copy of the coefficient field.
    change (geometricAction M.identify σ x).ofConv _ = τ (x.ofConv _)
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (τ.apply_symm_apply c).symm
  · intro a
    rw [modelEquiv_apply]
    exact geometricAction_apply M.identify σ x a

variable {R : Type*} [CommRing R] [Algebra k R]

/-- A geometric point regarded over the extension through `i`, and then on the
original group. -/
def mapPointAt (i : C →ₐ[k] R) :
    WithConv (M.obj →ₐ[C] C) →* WithConv (G.obj.obj →ₐ[k] R) :=
  letI : Algebra C R := i.toAlgebra
  (M.modelEquiv.restrictPointsMulEquiv R).toMonoidHom.comp (AlgHom.mapValue (Algebra.ofId C R))

/-- Extend the values of a point and then restrict along the model isomorphism. -/
theorem mapPointAt_eq_restrict (i : C →ₐ[k] R) (x : WithConv (M.obj →ₐ[C] C)) :
    M.mapPointAt i x =
      letI : Algebra C R := i.toAlgebra
      M.modelEquiv.restrictPointsMulEquiv R (AlgHom.mapValue (Algebra.ofId C R) x) :=
  (rfl)

/-- Restricting back to a coordinate defined over the ground field evaluates the
geometric point first and embeds the value by `i`. -/
@[simp] theorem mapPointAt_apply (i : C →ₐ[k] R) (x : WithConv (M.obj →ₐ[C] C))
    (a : G.obj.obj) :
    (M.mapPointAt i x).ofConv a = i (x.ofConv (M.modelEquiv (1 ⊗ₜ[k] a))) := by
  let : Algebra C R := i.toAlgebra
  rw [mapPointAt_eq_restrict]
  rw [BialgEquiv.restrictPointsMulEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv]
  rfl

/-- Acting on a geometric point compensates for a change of the embedding. -/
theorem mapPointAt_geometricAction (i j : C →ₐ[k] R)
    (hij : ∀ c, j (absoluteGaloisGroup.toAlgEquiv σ c) = i c)
    (x : WithConv (M.obj →ₐ[C] C)) :
    M.mapPointAt j (geometricAction M.identify σ x) = M.mapPointAt i x := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [mapPointAt_apply, mapPointAt_apply, modelEquiv_apply, geometricAction_apply, hij]

end ReductiveCommHopfAlgCat.GeometricModel

namespace LanglandsDual.AbsoluteRootData

variable (A : AbsoluteRootData.{u, v, w, z} G) (σ : absoluteGaloisGroup k)

private def correctedAction (g : WithConv (A.fiber.obj →ₐ[C] C)) :
    (A.fiber.obj →ₐ[C] C) ≃ (A.fiber.obj →ₐ[C] C) :=
  (WithConv.equiv _).symm.trans <| (geometricAction A.fiber.identify σ).toEquiv.trans <|
    (MulAut.conj g).toEquiv.trans (WithConv.equiv _)

private def correctedCoordinates (g : WithConv (A.fiber.obj →ₐ[C] C)) :
    A.fiber.obj ≃+* A.fiber.obj :=
  let e := HopfAlgebra.pointConjugationBialgEquiv (R := C) (H := A.fiber.obj) g
  e.toAlgEquiv.toRingEquiv.trans (coordChange A.fiber.modelEquiv (absoluteGaloisGroup.toAlgEquiv σ))

private theorem correctedAction_apply (g : WithConv (A.fiber.obj →ₐ[C] C))
    (z : A.fiber.obj →ₐ[C] C) (u : A.fiber.obj) :
    A.correctedAction σ g z u = absoluteGaloisGroup.toAlgEquiv σ
      (z (A.correctedCoordinates σ g u)) := by
  -- Under WithConv the last equivalence in correctedAction is conjugation by g.
  change (g * geometricAction A.fiber.identify σ (toConv z) * g⁻¹).ofConv u = _
  rw [← HopfAlgebra.comp_pointConjugationAlgHom_self, ofConv_toConv, AlgHom.comp_apply,
    ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  exact A.fiber.apply_geometricAction σ (toConv z) _

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The pinned Borel on points at an embedding of the geometric base. -/
def borelAt (i : C →ₐ[k] R) : Subgroup (WithConv (G.obj.obj →ₐ[k] R)) :=
  letI : Algebra C R := i.toAlgebra
  (CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.pinning.borel
    (CommAlgCat.of C R)).map (A.fiber.modelEquiv.restrictPointsMulEquiv R).toMonoidHom

/-- Test a point in the original group by transporting it back to the pinned Borel. -/
theorem mem_borelAt_iff_restrict (i : C →ₐ[k] R) (x : WithConv (G.obj.obj →ₐ[k] R)) :
    x ∈ A.borelAt i ↔
      letI : Algebra C R := i.toAlgebra
      (A.fiber.modelEquiv.restrictPointsMulEquiv R).symm x ∈
        CommHopfAlgCat.quotientPointsSubgroup A.fiber.obj A.pinning.borel (CommAlgCat.of C R) := by
  rw [borelAt, Subgroup.mem_map_equiv]

/-- Testing the image of a geometric point recovers membership in the original Borel. -/
@[simp] theorem mapPointAt_mem_borelAt_iff [Nontrivial R] (i : C →ₐ[k] R)
    (g : WithConv (A.fiber.obj →ₐ[C] C)) :
    A.fiber.mapPointAt i g ∈ A.borelAt i ↔ g ∈ borelPoints A.pinning := by
  let : Algebra C R := i.toAlgebra
  rw [A.mem_borelAt_iff_restrict, GeometricModel.mapPointAt_eq_restrict,
    MulEquiv.symm_apply_apply]
  exact CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup_iff _ _
    (Algebra.ofId C R).injective g

private theorem mem_borelAt (i : C →ₐ[k] R) (x : WithConv (G.obj.obj →ₐ[k] R)) :
    x ∈ A.borelAt i ↔ A.pinning.borel.toIdeal ≤ RingHom.ker (pointAt A.fiber.modelEquiv i x) := by
  rw [A.mem_borelAt_iff_restrict, CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker]
  rfl

private theorem pointAt_conjugate (i : C →ₐ[k] R) (g : WithConv (A.fiber.obj →ₐ[C] C))
    (x : WithConv (G.obj.obj →ₐ[k] R)) (a : A.fiber.obj) :
    pointAt A.fiber.modelEquiv i (A.fiber.mapPointAt i g * x * (A.fiber.mapPointAt i g)⁻¹) a =
      pointAt A.fiber.modelEquiv i x (HopfAlgebra.pointConjugationAlgHom g a) := by
  let : Algebra C R := i.toAlgebra
  let q := A.fiber.modelEquiv.restrictPointsMulEquiv R
  let u := AlgHom.mapValue (Algebra.ofId C R) g
  -- Use the same equivalence q for both the extended point and the conjugated point.
  change (q.symm (q u * x * (q u)⁻¹)).ofConv a = (q.symm x).ofConv _
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
  rw [← HopfAlgebra.comp_pointConjugationAlgHom]
  rfl

/-- The same element that corrects the Galois action on the geometric Borel
carries its points over the two embeddings into one another. -/
theorem mem_borelAt_iff (i j : C →ₐ[k] R)
    (hij : ∀ c, j (absoluteGaloisGroup.toAlgEquiv σ c) = i c)
    (g : WithConv (A.fiber.obj →ₐ[C] C))
    (hg : ∀ z, z ∈ borelPoints (S := C) A.pinning ↔
      g * geometricAction A.fiber.identify σ z * g⁻¹ ∈ borelPoints A.pinning)
    (x : WithConv (G.obj.obj →ₐ[k] R)) :
    x ∈ A.borelAt i ↔ A.fiber.mapPointAt j g * x * (A.fiber.mapPointAt j g)⁻¹ ∈ A.borelAt j := by
  rw [mem_borelAt, mem_borelAt]
  have hI : A.pinning.borel.toIdeal.IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr A.pinning.isReduced_quotient_borel
  refine le_ker_iff_of_equiv _ hI (A.correctedCoordinates σ g) (A.correctedAction σ g)
    (absoluteGaloisGroup.toAlgEquiv σ) (A.correctedAction_apply σ g) ?_ _ _ ?_
  · intro z
    have h := hg (toConv z)
    rw [borelPoints, CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at h
    exact h
  · intro a
    rw [pointAt_conjugate, pointAt_coordChange _ _ _ _ hij,
      ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
    rfl

end LanglandsDual.AbsoluteRootData

end TauCeti
