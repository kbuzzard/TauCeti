/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Separable.Closure
public import TauCeti.RepresentationTheory.Langlands.HodgeTate
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Prolongation
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AbsoluteLabels
import TauCeti.RepresentationTheory.Langlands.HodgeTate.Conjugacy

/-!
# The labelled p-adic comparison at one place over p

For each embedding into the coefficient field compare the actual
cocharacter classes. Vary the prolongation simultaneously on the
automorphic and the Galois sides.
-/

public section

noncomputable section

open NumberField IsDedekindDomain TauCeti TauCeti.PointTopology
open scoped NumberField AdicCompletionExtension SemidirectProduct

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] {G : ReductiveCommHopfAlgCat.{0} K} (D : Presentation G)
  [NumberField K] (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
  (ρ : D.Parameter (PadicAlgCl p))
variable (v : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver
  ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal})
local notation "L" => HeightOneSpectrum.adicCompletion K v.val
local notation "Hom" => L →ₐ[ℚ_[p]] PadicAlgCl p
local notation "Emb" => AlgebraicClosure K →ₐ[K] AlgebraicClosure L

/-- A model can include every local embedding at once. -/
theorem exists_model_at (s : D.Test) :
    ∃ M : D.Model s p ρ, ∀ τ : Hom, ∀ x, τ x ∈ M.field := by
  obtain ⟨M, hM⟩ := D.exists_model_over s p ρ
    (IntermediateField.normalClosure ℚ_[p] L (PadicAlgCl p))
  exact ⟨M, fun τ x ↦ hM (τ.fieldRange_le_normalClosure ⟨x, rfl⟩)⟩

/-- A faithful test and a finite field containing all labels exist for every section. -/
theorem exists_test_at : ∃ (s : D.Test) (M : D.Model s p ρ), ∀ τ : Hom, ∀ x, τ x ∈ M.field := by
  obtain ⟨s⟩ := (inferInstance : Nonempty D.Test)
  exact ⟨s, D.exists_model_at p ρ v s⟩

/-- The coefficient model at v contains the images of all local embeddings.
With HT(χ_cyc) = +1, take eigenvalue χ_cyc^m before projecting, or take invariants
after twisting by −m. Grade m corresponds to filtration index −m. Compare one
class for the whole grading. -/
def AtLabel (τ : Hom) (e : Emb) (x : D.absolute.character) : Prop :=
  ∃ (s : D.Test) (M : D.Model s p ρ), (∀ τ' : Hom, ∀ z, τ' z ∈ M.field) ∧
    M.Compares (Field.absoluteGaloisGroup.mapOfProlongation e)
      (absoluteGaloisGroupExtend ℚ_[p] L (separableClosure.algHomEquiv.symm τ)) x

theorem atLabel_iff (τ : Hom) (e : Emb) (x : D.absolute.character) :
    D.AtLabel p ρ v τ e x ↔
      ∃ (s : D.Test) (M : D.Model s p ρ), (∀ τ' : Hom, ∀ z, τ' z ∈ M.field) ∧
        M.Compares (Field.absoluteGaloisGroup.mapOfProlongation e)
          (absoluteGaloisGroupExtend ℚ_[p] L (separableClosure.algHomEquiv.symm τ)) x :=
  Iff.rfl

/-- In a fixed faithful test it is equivalent to verify the comparison in every
coefficient model. A sufficiently large model containing all labels always exists. -/
theorem atLabel_iff_exists_forall_model (τ : Hom) (e : Emb) (x : D.absolute.character) :
    D.AtLabel p ρ v τ e x ↔
      ∃ s : D.Test, ∀ M : D.Model s p ρ,
        M.Compares (Field.absoluteGaloisGroup.mapOfProlongation e)
          (absoluteGaloisGroupExtend ℚ_[p] L (separableClosure.algHomEquiv.symm τ)) x := by
  constructor
  · rintro ⟨s, M, _, h⟩
    exact ⟨s, fun N ↦ (M.compares_iff_of_model N x).mp h⟩
  · rintro ⟨s, h⟩
    obtain ⟨M, hM⟩ := D.exists_model_at p ρ v s
    exact ⟨s, M, hM, h M⟩

/-- The full condition at v. Here w assigns to each absolute label the
transported infinitesimal weight. For HT(χ_cyc) = +1 the eigenvalue χ_cyc^m
before projection corresponds to twist −m for invariants and index −m for the filtration. -/
def AtP (w : (AlgebraicClosure K →+* ℂ) → D.absolute.character) : Prop :=
  ∀ (τ : Hom) (e : Emb), D.AtLabel p ρ v τ e (w (ι.symm.toRingHom.comp
    ((algebraicClosureRingEquiv ℚ_[p] L (separableClosure.algHomEquiv.symm τ)).toRingHom.comp
      e.toRingHom)))

theorem atP_iff (w : (AlgebraicClosure K →+* ℂ) → D.absolute.character) :
    D.AtP p ι ρ v w ↔
      ∀ (τ : Hom) (e : Emb), D.AtLabel p ρ v τ e (w (ι.symm.toRingHom.comp
        ((algebraicClosureRingEquiv ℚ_[p] L (separableClosure.algHomEquiv.symm τ)).toRingHom.comp
          e.toRingHom))) :=
  Iff.rfl

/-- The comparison at one label only sees the predicted cocharacter class.
The witnesses for the finite model and for de Rhamness are unchanged. -/
theorem atLabel_iff_of_weightClass_eq (τ : Hom) (e : Emb) {x y : D.absolute.character}
    (h : DualCocharacter.classOf (D.weightCocharacter ℂ_[p] x) =
      DualCocharacter.classOf (D.weightCocharacter ℂ_[p] y)) :
    D.AtLabel p ρ v τ e x ↔ D.AtLabel p ρ v τ e y := by
  refine exists_congr fun s ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  exact M.compares_iff_of_classOf_eq _ _ h

/-- A Weyl transformation may be chosen independently for each label, but
at a fixed label the same element acts on the whole integral weight. -/
theorem atP_iff_of_weyl {x y : (AlgebraicClosure K →+* ℂ) → D.absolute.character}
    (h : ∀ σ, ∃ w : D.absolute.pairing.weylGroup, x σ = w.val.weightMap (y σ)) :
    D.AtP p ι ρ v x ↔ D.AtP p ι ρ v y := by
  refine forall_congr' fun τ ↦ forall_congr' fun e ↦ ?_
  apply D.atLabel_iff_of_weightClass_eq
  have he (σ : AlgebraicClosure K →+* ℂ) :
      DualCocharacter.classOf (D.weightCocharacter ℂ_[p] (x σ)) =
        DualCocharacter.classOf (D.weightCocharacter ℂ_[p] (y σ)) := by
    obtain ⟨w, hw⟩ := h σ
    rw [hw, classOf_weightCocharacter_weyl]
  exact he _

/-- The labelled test depends only on the global conjugacy class of the section.
One may use any finite model containing the local embeddings. -/
theorem atLabel_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : SemidirectProduct.ContinuousLift.classOf ρ = SemidirectProduct.ContinuousLift.classOf σ)
    (τ : Hom) (e : Emb) (x : D.absolute.character) :
    D.AtLabel p ρ v τ e x ↔ D.AtLabel p σ v τ e x := by
  rw [atLabel_iff_exists_forall_model, atLabel_iff_exists_forall_model]
  refine exists_congr fun s ↦ ?_
  obtain ⟨M, _⟩ := D.exists_model_at p ρ v s
  obtain ⟨N, _⟩ := D.exists_model_at p σ v s
  exact ⟨fun ha N' ↦ (M.compares_iff_of_conjugate N' h x).mp (ha M),
    fun hb M' ↦ (M'.compares_iff_of_conjugate N h x).mpr (hb N)⟩

theorem atP_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : SemidirectProduct.ContinuousLift.classOf ρ = SemidirectProduct.ContinuousLift.classOf σ)
    (w : (AlgebraicClosure K →+* ℂ) → D.absolute.character) :
    D.AtP p ι ρ v w ↔ D.AtP p ι σ v w :=
  forall_congr' fun τ ↦ forall_congr' fun e ↦ D.atLabel_iff_of_classOf_eq p ρ v σ h τ e _

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
  (Subtype.mk p Fact.out)
local notation "𝒱" => {w : HeightOneSpectrum (𝓞 K) //
  Ideal.LiesOver (HeightOneSpectrum.asIdeal w) (HeightOneSpectrum.asIdeal vₚ)}

/-- Quantifying over local embeddings and prolongations at every place above `p` is
equivalent to asking for a compatible diagram for each absolute label. In particular
the same prolongation is used for the Galois action and the weight. -/
theorem forall_atP_iff (w : (AlgebraicClosure K →+* ℂ) → D.absolute.character) :
    (∀ v, D.AtP p ι ρ v w) ↔ ∀ σ : AlgebraicClosure K →+* ℂ,
      ∃ (v : 𝒱) (τ : v.val.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p)
        (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.val.adicCompletion K)),
        (∀ x, ι (σ x) = algebraicClosureRingEquiv ℚ_[p] (v.val.adicCompletion K)
          (separableClosure.algHomEquiv.symm τ) (e x)) ∧ D.AtLabel p ρ v τ e (w σ) := by
  let j (v : 𝒱) (τ : v.val.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) :=
    algebraicClosureRingEquiv ℚ_[p] (v.val.adicCompletion K) (separableClosure.algHomEquiv.symm τ)
  have hj (v : 𝒱) (τ : v.val.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p) (x) :
      j v τ (algebraMap (v.val.adicCompletion K) _ x) = τ x :=
    (algebraicClosureRingEquiv_algebraMap ℚ_[p] _
      (separableClosure.algHomEquiv.symm τ) x).trans
        (τ.coe_separableClosureAlgHomEquiv_symm_apply x)
  let a := RingEquiv.adicCompletionAbsoluteLabelEquiv (K := K) (p := p)
    (E := AlgebraicClosure K) ι j hj
  have ha (v : 𝒱) (τ : v.val.adicCompletion K →ₐ[ℚ_[p]] PadicAlgCl p)
      (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.val.adicCompletion K)) :
      ι.symm.toRingHom.comp ((j v τ).toRingHom.comp e.toRingHom) = a ⟨v, τ, e⟩ := by
    rw [← Equiv.symm_apply_eq]
    exact (RingEquiv.adicCompletionAbsoluteLabelEquiv_symm_apply_eq_iff ι j hj _ v τ e).mpr
      fun x ↦ ι.apply_symm_apply _
  constructor
  · intro h σ
    obtain ⟨⟨v, τ, e⟩, rfl⟩ := a.surjective σ
    exact ⟨v, τ, e, RingEquiv.adicCompletionAbsoluteLabelEquiv_apply ι j hj v τ e,
      (ha v τ e) ▸ h v τ e⟩
  · intro h v τ e
    obtain ⟨v', τ', e', he, h'⟩ := h (a ⟨v, τ, e⟩)
    have hz := (a.symm_apply_apply ⟨v, τ, e⟩).symm.trans
      ((RingEquiv.adicCompletionAbsoluteLabelEquiv_symm_apply_eq_iff ι j hj _ _ _ _).mpr he)
    cases hz
    exact (ha v τ e).symm ▸ h'

end TauCeti.LanglandsDual.Presentation
