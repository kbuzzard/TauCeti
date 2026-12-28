/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.RealParameter
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.RealPlaceEmbedding

/-!
# Comparison at complex conjugation

Use the actual value of the global Galois section. The conjugating
element belongs to the connected dual group. Transporting the involution
to the coefficient field gives the same test as transporting the section
value back to the complex numbers and comparing the two classes. Changing
the real localization conjugates both elements. The lift provided by the
section can differ from the one acting on the Weil parameter.

See Buzzard–Gee, Conjecture 3.2.1, the condition at a real place.
-/

public section

noncomputable section

open TauCeti.PointTopology TauCeti.ClassFieldTheory Field
open scoped SemidirectProduct

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance 2000] Ring.toIntAlgebra

universe u

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation G)
  {R S : Type*} [CommRing R] [CommRing S]

/-- Conjugacy in the L-group by elements of the connected dual. -/
def dualConjugacy (R : Type*) [CommRing R] : Setoid (D.LGroup R) :=
  letI : MulAction (D.Points R) (D.LGroup R) :=
    MulAction.compHom _ (ConjAct.toConjAct.toMonoidHom.comp
      (SemidirectProduct.inl : D.Points R →* D.LGroup R))
  MulAction.orbitRel (D.Points R) (D.LGroup R)

/-- The conjugacy class of an L-group element under the connected dual. -/
def dualClass (x : D.LGroup R) : Quotient (D.dualConjugacy R) := Quotient.mk _ x

theorem dualClass_eq_iff (x y : D.LGroup R) :
    D.dualClass x = D.dualClass y ↔
      ∃ g : D.Points R, SemidirectProduct.inl g * x * (SemidirectProduct.inl g)⁻¹ = y := by
  rw [eq_comm, dualClass, dualClass, Quotient.eq]
  rfl

/-- Translating two elements by conjugation by possibly different lifts of
one Galois element preserves and reflects equality of their dual conjugacy classes. -/
theorem dualClass_conj_eq_iff {g h : D.LGroup R} (hg : g.right = h.right) (x y : D.LGroup R) :
    D.dualClass (g * x * g⁻¹) = D.dualClass (h * y * h⁻¹) ↔
      D.dualClass x = D.dualClass y := by
  have transport {a b : D.LGroup R} (hab : a.right = b.right) {s t : D.LGroup R}
      (hst : D.dualClass s = D.dualClass t) :
      D.dualClass (a * s * a⁻¹) = D.dualClass (b * t * b⁻¹) := by
    obtain ⟨z, hz⟩ := (D.dualClass_eq_iff s t).mp hst
    let w : D.LGroup R := b * SemidirectProduct.inl z * a⁻¹
    have hw : w.right = 1 := by simp [w, hab]
    refine (D.dualClass_eq_iff _ _).mpr ⟨w.left, ?_⟩
    rw [SemidirectProduct.inl_left_of_right_eq_one hw]
    simpa [w, mul_assoc] using congrArg (fun v ↦ b * v * b⁻¹) hz
  refine ⟨fun he ↦ ?_, transport hg⟩
  have hi : (g⁻¹).right = (h⁻¹).right := by simp [hg]
  simpa [mul_assoc] using transport hi he

/-- Extension of coefficients respects conjugacy by the connected dual. -/
theorem dualClass_mapValue (f : R →ₐ[ℤ] S) {x y : D.LGroup R}
    (h : D.dualClass x = D.dualClass y) :
    D.dualClass (Langlands.LGroup.mapValue D.coordinateAction f x) =
      D.dualClass (Langlands.LGroup.mapValue D.coordinateAction f y) := by
  obtain ⟨g, hg⟩ := (D.dualClass_eq_iff _ _).mp h
  rw [← hg, map_mul, map_mul, map_inv, Langlands.LGroup.mapValue_inl]
  exact (D.dualClass_eq_iff _ _).mpr ⟨_, rfl⟩

variable [TopologicalSpace R] (ι : ℂ ≃+* R) (ρ : D.Parameter R) {c : absoluteGaloisGroup k}

/-- The conjugacy test at a complex conjugation, over the coefficient field of the section. -/
def MatchesReal (r : D.RealParameter c) : Prop :=
  ∃ y : D.Points R,
    SemidirectProduct.inl y * ρ.val c * (SemidirectProduct.inl y)⁻¹ =
      Langlands.LGroup.mapValueMulEquiv D.coordinateAction ι.toIntAlgEquiv r.alpha

/-- The same test on conjugacy classes over the complex numbers. -/
theorem matchesReal_iff (r : D.RealParameter c) :
    D.MatchesReal ι ρ r ↔
      D.dualClass
        ((Langlands.LGroup.mapValueMulEquiv D.coordinateAction ι.toIntAlgEquiv).symm (ρ.val c)) =
        D.dualClass r.alpha := by
  rw [MatchesReal, ← dualClass_eq_iff]
  constructor
  · intro h
    have he := D.dualClass_mapValue (ι.toIntAlgEquiv.symm : R →ₐ[ℤ] ℂ) h
    simpa only [← Langlands.LGroup.mapValueMulEquiv_symm_apply,
      MulEquiv.symm_apply_apply] using he
  · intro h
    have he := D.dualClass_mapValue (ι.toIntAlgEquiv : ℂ →ₐ[ℤ] R) h
    simpa only [← Langlands.LGroup.mapValueMulEquiv_apply, MulEquiv.apply_symm_apply] using he

/-- Both square roots of minus one give the same test on complex conjugation. -/
theorem matchesReal_iff_involutionAt (r : D.RealParameter c) {i : ℂˣ} (hi : i ^ 2 = -1) :
    D.MatchesReal ι ρ r ↔
      D.dualClass
        ((Langlands.LGroup.mapValueMulEquiv D.coordinateAction ι.toIntAlgEquiv).symm (ρ.val c)) =
        D.dualClass (r.val.involutionAt i) := by
  obtain ⟨g, hg⟩ := r.exists_conj_alpha hi
  rw [D.realIncl_eq_inl] at hg
  rw [D.matchesReal_iff, (D.dualClass_eq_iff _ _).mpr ⟨_, hg⟩]

/-- Transport both the real parameter and the chosen complex conjugation.
The two lifts of the change of localization can differ in the connected dual. -/
theorem matchesReal_iff_of_conj {d : absoluteGaloisGroup k}
    (r : D.RealParameter c) (s : D.RealParameter d) (g : D.LGroup ℂ)
    (h : ∀ w, g * r.val.weil w * g⁻¹ = s.val.weil w) :
    D.MatchesReal ι ρ r ↔ D.MatchesReal ι ρ s := by
  have hd : g.right * c * g.right⁻¹ = d := by
    simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      r.property, s.property] using congrArg SemidirectProduct.right (h WeilGroupReal.j)
  have hg : (ρ.val g.right).right =
      (Langlands.LGroup.mapValueMulEquiv D.coordinateAction ι.toIntAlgEquiv g).right := by
    rw [Langlands.LGroup.mapValueMulEquiv_apply, Langlands.LGroup.mapValue_right]
    exact DFunLike.congr_fun ρ.property _
  rw [MatchesReal, MatchesReal, ← dualClass_eq_iff, ← dualClass_eq_iff,
    ← r.conjugate_alpha s g h, ← hd, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  exact (D.dualClass_conj_eq_iff hg _ _).symm

@[simp↓]
theorem matchesReal_conjugate_iff (r : D.RealParameter c) (g : D.LGroup ℂ) :
    D.MatchesReal ι ρ (r.conjugate g) ↔ D.MatchesReal ι ρ r :=
  (D.matchesReal_iff_of_conj ι ρ r (r.conjugate g) g
    (fun z ↦ (r.conjugate_weil g z).symm)).symm

theorem matchesReal_iff_of_classOf_eq (σ : D.Parameter R)
    (h : TauCeti.SemidirectProduct.ContinuousLift.classOf ρ =
      TauCeti.SemidirectProduct.ContinuousLift.classOf σ) (r : D.RealParameter c) :
    D.MatchesReal ι ρ r ↔ D.MatchesReal ι σ r := by
  obtain ⟨x, hx⟩ :=
    (TauCeti.SemidirectProduct.ContinuousLift.classOf_eq_classOf_iff ρ σ).mp h
  have he := (D.dualClass_eq_iff _ _).mpr ⟨x, hx c⟩
  rw [MatchesReal, MatchesReal, ← dualClass_eq_iff, ← dualClass_eq_iff, he]

variable {D}

/-- Precomposing the embedding by σ changes the complex conjugation to
σ⁻¹ c σ. Conjugate the parameter by the pinned lift of σ⁻¹. Both the
change of embedding and the resulting Weil homomorphism are forced.
The latter also determines the morphism of tori. -/
theorem RealParameter.existsUnique_relabel {v : NumberField.InfinitePlace k}
    {d : absoluteGaloisGroup k} {hc : GaloisRep.IsComplexConjugation v c}
    {hd : GaloisRep.IsComplexConjugation v d} [Algebra k ℝ]
    (h : GaloisRep.RealPlaceEmbedding hc) (h' : GaloisRep.RealPlaceEmbedding hd)
    (r : D.RealParameter c) :
    ∃! s : D.RealParameter d, ∃ σ : absoluteGaloisGroup k,
      (h.comp σ).embedding = h'.embedding ∧ ∀ z,
        SemidirectProduct.inr σ⁻¹ * r.val.weil z * SemidirectProduct.inr σ =
          s.val.weil z := by
  obtain ⟨σ, hs, hu⟩ := h.existsUnique_comp h'
  have hd' := h.inv_mul_mul_eq_of_comp h' hs
  let g : D.LGroup ℂ := SemidirectProduct.inr σ⁻¹
  have hg : g.right * c * g.right⁻¹ = d := by
    simpa only [g, SemidirectProduct.right_inr, inv_inv] using hd'
  subst d
  refine ⟨r.conjugate g, ⟨σ, hs, fun z ↦ ?_⟩, ?_⟩
  · rw [r.conjugate_weil]
    simp only [g, ← map_inv, inv_inv]
  · rintro s ⟨τ, he, hw⟩
    obtain rfl := hu τ he
    apply RealParameter.ext
    intro z
    rw [← hw, r.conjugate_weil]
    simp only [g, ← map_inv, inv_inv]

end TauCeti.LanglandsDual.Presentation
