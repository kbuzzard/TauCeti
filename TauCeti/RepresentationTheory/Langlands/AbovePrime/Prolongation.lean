/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AtPrime
import TauCeti.RepresentationTheory.Langlands.HodgeTate.Conjugacy
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.NumberTheory.GaloisRepresentation.DeRham.OfGL

/-!
# Changing the prolongation at a place over p

Precomposing the chosen prolongation by an absolute Galois element changes both
the local representation and the weight. The value of the section at the inverse
element transports the entire labelled grading in a fixed faithful test. Its
connected part is absorbed by conjugacy and its finite part acts on the weight.

We use HT(χ_cyc) = +1. In degree m the eigenvalue before projection is χ_cyc^m,
the invariant twist is −m and the filtration index is −m.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Field.absoluteGaloisGroup
open scoped NumberField AdicCompletionExtension
open TauCeti.PointTopology Matrix Representation
open scoped MatrixGroups

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance 2000] Ring.toIntAlgebra

section Local

variable {k : Type} [Field k] {G : ReductiveCommHopfAlgCat.{0} k} {D : Presentation G}
  {s : D.Test} {p : ℕ} [Fact p.Prime] {ρ : D.Parameter (PadicAlgCl p)}
  {M : D.Model s p ρ} {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ]
  {d d' : Γ →ₜ* Field.absoluteGaloisGroup k}
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

namespace Model

private theorem transport_inl (b : D.FiniteLGroup ℂ_[p]) (σ : Field.absoluteGaloisGroup k)
    (hb : b.right = D.absolute.splittingMap σ) (g : D.Points ℂ_[p])
    (x : D.absolute.character) (t : ℂ_[p]ˣ) :
    let r := b.left * D.galoisActionOnPoints ℂ_[p] σ g
    b * _root_.SemidirectProduct.inl (g * D.model.cocharacterPoints x t * g⁻¹) * b⁻¹ =
      _root_.SemidirectProduct.inl (r * D.model.cocharacterPoints
        (D.absolute.pairing.weightRepresentation
          (D.absolute.base.basedAut.subtype.comp D.absolute.galoisAction) σ x) t * r⁻¹) := by
  dsimp only
  rw [_root_.SemidirectProduct.mul_inl_mul_inv, hb, ← D.galoisActionOnPoints_cocharacter,
    D.galoisActionOnPoints_factor]
  simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]
  rfl

/-- Conjugating the localization by σ transports the predicted weight by σ.
The same model and the same label on the local field work for the new localization. -/
theorem Compares.of_conj_localization {x : D.absolute.character} (h : M.Compares d j x)
    (σ : Field.absoluteGaloisGroup k) (hd : ∀ γ, d' γ = σ * d γ * σ⁻¹) :
    M.Compares d' j (D.absolute.pairing.weightRepresentation
      (D.absolute.base.basedAut.subtype.comp D.absolute.galoisAction) σ x) := by
  rw [M.compares_iff] at h ⊢
  obtain ⟨hdr, μ, hμ, hc⟩ := h
  obtain ⟨g, rfl⟩ := (DualCocharacter.classOf_eq_classOf_iff _ _).mp hc
  have hi {H : Type} [Monoid H] (u : Field.absoluteGaloisGroup k →* H) (γ : Γ) :
      u σ * u (d γ) = u (d' γ) * u σ := by
    rw [← map_mul, ← map_mul, hd, inv_mul_cancel_right]
  let c := (D.project _ ρ).val σ
  let f := IsScalarTower.toAlgHom ℚ (PadicAlgCl p) ℂ_[p]
  let b : D.FiniteLGroup ℂ_[p] := ⟨(f.restrictScalars ℤ).mapValue c.left, c.right⟩
  have hb : b.right = D.absolute.splittingMap σ := (D.project _ ρ).right_apply σ
  let y := b.left * D.galoisActionOnPoints ℂ_[p] σ g
  let x' := D.absolute.pairing.weightRepresentation
    (D.absolute.base.basedAut.subtype.comp D.absolute.galoisAction) σ x
  refine ⟨?_, DualCocharacter.conj (D.weightCocharacter ℂ_[p] x') y, ?_,
    DualCocharacter.classOf_conj _ _⟩
  · rw [ContinuousRep.toRepresentation_ofFramed] at hdr ⊢
    have e := (M.matrices σ).ofGLIntertwiner (ρ := (M.matrices.comp d).toMonoidHom)
      (σ := (M.matrices.comp d').toMonoidHom) (hi M.matrices.toMonoidHom)
    exact ((e.restrictScalars ℚ_[p]).isDeRham_iff j).mp hdr
  · let r := ofGL (s.realize ℂ_[p])
    have hr : r b = (GeneralLinearGroup.map (algebraMap (PadicAlgCl p) ℂ_[p])
        (D.linear s ρ σ)).val.mulVecLin := by
      dsimp only [r]
      rw [D.linear_apply, ofGL_apply, Matrix.toLin'_apply']
      exact congrArg (fun a : GL (Fin s.dim) ℂ_[p] ↦ a.val.mulVecLin) (s.realize_mapValue f c)
    refine hμ.of_equiv (.mk (.ofBijective (r b) (r.apply_bijective b)) ?_) ?_
    · intro t
      have hnormal (z : D.Points ℂ_[p]) :
          s.normalRep ℂ_[p] z = r (_root_.SemidirectProduct.inl z) := by
        dsimp only [r]
        rw [s.normalRep_apply ℂ_[p] z, ofGL_apply, Matrix.toLin'_apply']
      change r b * s.normalRep ℂ_[p]
        (DualCocharacter.points (DualCocharacter.conj (D.weightCocharacter ℂ_[p] x) g) t) =
        s.normalRep ℂ_[p]
          (DualCocharacter.points (DualCocharacter.conj (D.weightCocharacter ℂ_[p] x') y) t) * r b
      dsimp only [y, x']
      rw [DualCocharacter.points_conj_apply, points_weightCocharacter,
        DualCocharacter.points_conj_apply, points_weightCocharacter,
        hnormal, hnormal, ← transport_inl b σ hb g x t, ← map_mul, ← map_mul, inv_mul_cancel_right]
    · intro m
      change (j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m).map (r b) =
        j.framedHodgeTateSpace (M.matrices.comp d').toMonoidHom m
      rw [framedHodgeTateSpace_eq_linear, framedHodgeTateSpace_eq_linear, hr]
      exact j.map_framedHodgeTateSpace (r := ((D.linear s ρ).comp d).toMonoidHom)
        (r' := ((D.linear s ρ).comp d').toMonoidHom) (D.linear s ρ σ)
        (hi (D.linear s ρ).toMonoidHom) m

end Model

end Local

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver
attribute [local instance high] Algebra.IsAlgebraic.of_finite
  Algebra.IsAlgebraic.isSeparable_of_perfectField

variable {K : Type} [Field K] [NumberField K] {G' : ReductiveCommHopfAlgCat.{0} K}
  (A : Presentation G') (p : ℕ) [Fact p.Prime]
  (ι : ℂ ≃+* PadicAlgCl p) (η : A.Parameter (PadicAlgCl p))
  (v : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal})
local notation "L" => HeightOneSpectrum.adicCompletion K v.val
local notation "Hom" => L →ₐ[ℚ_[p]] PadicAlgCl p
local notation "Emb" => AlgebraicClosure K →ₐ[K] AlgebraicClosure L

local notation "lab" τ:arg e:arg => RingHom.comp (RingEquiv.toRingHom (RingEquiv.symm ι))
  (RingHom.comp (RingEquiv.toRingHom (algebraicClosureRingEquiv ℚ_[p] L
    (TauCeti.separableClosure.algHomEquiv.symm τ))) (AlgHom.toRingHom e))

variable (f : (AlgebraicClosure K →+* ℂ) → A.absolute.character)
  (hf : ∀ σ : AlgebraicClosure K →+* ℂ, ∀ γ : Field.absoluteGaloisGroup K,
    f (σ.comp (toAlgEquiv γ).toRingHom) =
      A.absolute.pairing.weightRepresentation
        (A.absolute.base.basedAut.subtype.comp A.absolute.galoisAction) γ⁻¹ (f σ))

/-- Use a fixed prolongation for all local labels, both in the localization
of the Galois representation and in the absolute weight. -/
def AtPWith (e : Emb) : Prop :=
  ∀ τ : Hom, A.AtLabel p η v τ e (f (lab τ e))

theorem atPWith_iff (e : Emb) :
    A.AtPWith p ι η v f e ↔
      ∀ τ : Hom, A.AtLabel p η v τ e (f (lab τ e)) :=
  Iff.rfl

include hf

/-- At a fixed local label it suffices to test one extension to the algebraic
closure if the predicted weights transform equivariantly. Change the
localization and the predicted weight together. -/
theorem forall_atLabel_iff_at (τ : Hom) (e : Emb) :
    (∀ e' : Emb, A.AtLabel p η v τ e' (f (lab τ e'))) ↔
      A.AtLabel p η v τ e (f (lab τ e)) := by
  simp only [A.atLabel_iff]
  refine ⟨fun h ↦ h e, ?_⟩
  rintro ⟨t, N, hN, ht⟩ e'
  obtain ⟨γ, rfl, _⟩ := existsUnique_comp_toAlgEquiv e e'
  refine ⟨t, N, hN, ?_⟩
  change N.Compares (mapOfProlongation (e.comp (toAlgEquiv γ).toAlgHom)) _
    (f ((lab τ e).comp (toAlgEquiv γ).toRingHom))
  rw [hf]
  exact ht.of_conj_localization γ⁻¹ fun g ↦ by
    rw [inv_inv, mapOfProlongation_comp_toAlgEquiv]

/-- For equivariant weights a single prolongation at v suffices for all local embeddings. -/
theorem atP_iff_at (e : Emb) :
    A.AtP p ι η v f ↔ A.AtPWith p ι η v f e := by
  rw [A.atP_iff, A.atPWith_iff]
  exact forall_congr' fun τ ↦ A.forall_atLabel_iff_at p ι η v f hf τ e

end TauCeti.LanglandsDual.Presentation
