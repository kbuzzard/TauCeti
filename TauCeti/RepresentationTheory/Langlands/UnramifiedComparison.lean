/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.RepresentationTheory.Automorphic.AdelicPoints
public import TauCeti.RepresentationTheory.Langlands.Parameter
public import TauCeti.RepresentationTheory.Langlands.UnramifiedAtPoint
public import TauCeti.RepresentationTheory.Satake.Absolute

/-!
# The unramified condition for a Galois section and an automorphic representation

At a finite place away from the coefficient prime, use the same point of the dual torus
for the normalized spherical Hecke character and the whole unramified Weil homomorphism.
The local restriction of the Galois section and the identification of the Borel pairs
use the same embedding of algebraic closures. One prescribed embedding suffices,
since its change acts on both the point and the restriction. We take geometric Frobenius.

See Buzzard and Gee, The conjectural connections between automorphic representations and
Galois representations, Conjecture 3.2.1.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Filter
open TauCeti.AdelicPoints TauCeti.PointTopology TauCeti.GlobalNumberFields
open TauCeti.ClassFieldTheory TauCeti.SemidirectProduct ValuativeRel
open scoped NumberField

namespace TauCeti.LanglandsDual

open TauCeti.Langlands Field.absoluteGaloisGroup

/-- Transport local points along the base change adjunction as a topological group. -/
def localCoordinates {K : Type} [Field K] (G : ReductiveCommHopfAlgCat.{0} K)
    (L : Type) [Field L] [Algebra K L]
    [TopologicalSpace L] [IsTopologicalRing L] :
    WithConv (G.obj.obj →ₐ[K] L) ≃ₜ*
      WithConv (FiniteTypeCommHopfAlgCat.baseChange (K := L) G.obj →ₐ[L] L) :=
  PointTopology.baseChangePointsContinuousMulEquiv (k := K) (K := L) (A := G.obj.obj) (R := L)

namespace Presentation

section

universe u

variable {K : Type u} [Field K] {G : ReductiveCommHopfAlgCat.{u} K} (D : Presentation G)
  {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S)

/-- Map a dual torus point into the dual group after changing the
coefficient ring. This uses the abstract homomorphism on units. -/
def satakePoint : (Multiplicative D.absolute.cocharacter →* Rˣ) →* D.Points S :=
  D.model.torusPoints.comp (MonoidHom.compHom (Units.map ι.toMonoidHom))

theorem satakePoint_apply (t : Multiplicative D.absolute.cocharacter →* Rˣ) :
    D.satakePoint ι t = D.model.torusPoints ((Units.map ι.toMonoidHom).comp t) :=
  (rfl)

/-- The ring map changes coefficients only. The action stays
contragredient to the action on the original cocharacter lattice. -/
theorem galoisActionOnPoints_satakePoint (σ : Field.absoluteGaloisGroup K)
    (t : Multiplicative D.absolute.cocharacter →* Rˣ) :
    D.galoisActionOnPoints S σ (D.satakePoint ι t) =
      D.satakePoint ι ((D.absolute.pairing.flip.weightRepresentation
        (D.absolute.base.flip.basedAut.subtype.comp
          D.absolute.dualGaloisAction)).toMulAut.dualAction Rˣ σ t) := by
  let a := (D.absolute.pairing.flip.weightRepresentation
    (D.absolute.base.flip.basedAut.subtype.comp D.absolute.dualGaloisAction)).toMulAut
  let f := Units.map ι.toMonoidHom
  change D.galoisActionOnPoints _ σ (D.model.torusPoints (f.comp t)) =
    D.model.torusPoints (f.comp (a.dualAction Rˣ σ t))
  refine (D.galoisActionOnPoints_torus σ (f.comp t)).trans ?_
  apply congrArg
  refine MonoidHom.ext fun y ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.dualAction_apply, MonoidHom.dualAction_apply,
    MonoidHom.comp_apply]

end

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {K : Type} [Field K] [NumberField K] {G : ReductiveCommHopfAlgCat.{0} K}
  (D : Presentation G) {aux : AutomorphicData K G.obj.obj}
  (π : AutomorphicRepresentation.{0, 0} aux)
  {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
  (ρ : D.Parameter (PadicAlgCl p)) (v : HeightOneSpectrum (𝓞 K))

local notation "Fᵥ" => HeightOneSpectrum.adicCompletion K v
local notation "Vf" => HeightOneSpectrum (𝓞 K)
local notation "Emb" => AlgebraicClosure K →ₐ[K] AlgebraicClosure Fᵥ

/-- Use the image of the Satake point in the connected dual with coefficients extended by ι. -/
def MatchesWeil (e : Emb) (t : Multiplicative D.absolute.cocharacter →* ℂˣ) : Prop :=
  IsUnramifiedAtPoint Fᵥ (D.satakePoint ι.toRingHom t)
    (ContinuousLift.cocycle (ContinuousSection.restrict (mapOfProlongation e) ρ))

theorem matchesWeil_iff (e : Emb) (t : Multiplicative D.absolute.cocharacter →* ℂˣ) :
    D.MatchesWeil ι ρ v e t ↔
      IsUnramifiedAtPoint Fᵥ (D.satakePoint ι.toRingHom t)
        (ContinuousLift.cocycle (ContinuousSection.restrict (mapOfProlongation e) ρ)) :=
  Iff.rfl

theorem matchesWeil_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : ContinuousLift.classOf ρ = ContinuousLift.classOf σ)
    (e : Emb) (t : Multiplicative D.absolute.cocharacter →* ℂˣ) :
    D.MatchesWeil ι ρ v e t ↔ D.MatchesWeil ι σ v e t :=
  isUnramifiedAtPoint_restrict_iff (mapOfProlongation e) _ h

open Classical in
/-- A single torus point realizes both the Satake and Weil tests at this prolongation. -/
def MatchesAtFiniteWith (e : Emb) : Prop :=
  ∃ (d : Satake.UnramifiedData D.absolute e)
      (t : Multiplicative D.absolute.cocharacter →* ℂˣ),
    d.satake.IsSatakeParameter (d.localPoint t)
      ((π.finite v).comp (localCoordinates G Fᵥ).symm.toMulEquiv.toMonoidHom) ∧
      D.MatchesWeil ι ρ v e t

open Classical in
theorem matchesAtFiniteWith_iff (e : Emb) :
    D.MatchesAtFiniteWith π ι ρ v e ↔
      ∃ (d : Satake.UnramifiedData D.absolute e)
          (t : Multiplicative D.absolute.cocharacter →* ℂˣ),
        d.satake.IsSatakeParameter (d.localPoint t)
          ((π.finite v).comp (localCoordinates G Fᵥ).symm.toMulEquiv.toMonoidHom) ∧
          D.MatchesWeil ι ρ v e t :=
  Iff.rfl

/-- The same match is required for each prolongation. -/
def MatchesAtFinite : Prop :=
  ∀ e : Emb, D.MatchesAtFiniteWith π ι ρ v e

theorem matchesAtFinite_iff :
    D.MatchesAtFinite π ι ρ v ↔ ∀ e : Emb, D.MatchesAtFiniteWith π ι ρ v e :=
  Iff.rfl

/-- Act on the Satake point by the same element that transports the restriction
of the Galois parameter from one prolongation to the other. -/
theorem MatchesWeil.of_relabel {e : Emb} {t : Multiplicative D.absolute.cocharacter →* ℂˣ}
    (h : D.MatchesWeil ι ρ v e t) (j : Emb) (σ : Field.absoluteGaloisGroup K)
    (he : j.comp (toAlgEquiv σ).toAlgHom = e) :
    D.MatchesWeil ι ρ v j
      ((D.absolute.pairing.flip.weightRepresentation
        (D.absolute.base.flip.basedAut.subtype.comp
          D.absolute.dualGaloisAction)).toMulAut.dualAction ℂˣ σ t) := by
  rw [MatchesWeil] at h ⊢
  have hσ := h.of_conj (g := mapOfProlongation j) σ (fun γ ↦ by
    rw [← he, mapOfProlongation_comp_toAlgEquiv])
  rw [D.galoisActionOnPoints_satakePoint] at hσ
  exact hσ

/-- Moving the Satake point within its twisted torus class preserves the
Weil comparison for the same localization of the section. -/
theorem matchesWeil_twist_iff (e : Emb) {F : WeilGroup Fᵥ}
    (hF : IsArithFrobeniusLift Fᵥ (weilToAbsolute Fᵥ F)⁻¹)
    (t y : Multiplicative D.absolute.cocharacter →* ℂˣ) :
    let a := (D.absolute.pairing.flip.weightRepresentation
      (D.absolute.base.flip.basedAut.subtype.comp D.absolute.dualGaloisAction)).toMulAut
    D.MatchesWeil ι ρ v e
      (y * t * (a.dualAction ℂˣ (mapOfProlongation e (weilToAbsolute Fᵥ F)) y)⁻¹) ↔
        D.MatchesWeil ι ρ v e t := by
  dsimp only [MatchesWeil]
  rw [map_mul, map_mul, (D.satakePoint ι.toRingHom).map_inv, ← D.galoisActionOnPoints_satakePoint]
  exact isUnramifiedAtPoint_twist_iff hF (D.satakePoint ι.toRingHom y)

/-- It suffices to match the Satake and Weil parameters for one prescribed
embedding of algebraic closures. -/
theorem matchesAtFinite_iff_at (e : Emb) :
    D.MatchesAtFinite π ι ρ v ↔ D.MatchesAtFiniteWith π ι ρ v e := by
  refine ⟨fun h ↦ h e, ?_⟩
  rintro ⟨d, t, hs, hw⟩ j
  obtain ⟨σ, he, _⟩ := existsUnique_comp_toAlgEquiv j e
  obtain ⟨I, hi⟩ := d.exists_identification_localPoint_eq j σ he
  refine ⟨⟨d.satake, I⟩, _, ?_, hw.of_relabel D ι ρ v j σ he⟩
  rw [hi]
  exact hs

theorem matchesAtFinite_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : ContinuousLift.classOf ρ = ContinuousLift.classOf σ) :
    D.MatchesAtFinite π ι ρ v ↔ D.MatchesAtFinite π ι σ v :=
  forall_congr' fun e ↦ exists_congr fun _ ↦ exists_congr fun t ↦
    and_congr_right fun _ ↦ D.matchesWeil_iff_of_classOf_eq ι ρ v σ h e t

open Classical in
theorem matchesAtFinite_iff_of_equiv (π' : AutomorphicRepresentation.{0, 0} aux)
    (e : (π.finite v).Equiv (π'.finite v)) :
    D.MatchesAtFinite π ι ρ v ↔ D.MatchesAtFinite π' ι ρ v := by
  have f : Representation.Equiv
      ((π.finite v).comp (localCoordinates G Fᵥ).symm.toMulEquiv.toMonoidHom)
      ((π'.finite v).comp (localCoordinates G Fᵥ).symm.toMulEquiv.toMonoidHom) :=
    Representation.Equiv.mk e.toLinearEquiv fun g ↦
      e.isIntertwining' ((localCoordinates G Fᵥ).symm g)
  refine forall_congr' fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h ↦ h.map f, fun h ↦ h.map f.symm⟩

open Classical in
/-- At a matching place the actual finite factor has a nonzero hyperspecial fixed vector. -/
theorem MatchesAtFinite.hasNonzeroHyperspecialFixedVector (h : D.MatchesAtFinite π ι ρ v) :
    Representation.HasNonzeroHyperspecialFixedVector 𝒪[Fᵥ]
      ((π.finite v).comp (localCoordinates G Fᵥ).symm.toMulEquiv.toMonoidHom) := by
  obtain ⟨_, _, ht, _⟩ := h IsAlgClosed.lift
  exact ht.hasNonzeroHyperspecialFixedVector

/-- The simultaneous finite-place condition with the places above p excluded. -/
def MatchesAway : Prop :=
  ∀ᶠ v : Vf in cofinite, (p : 𝓞 K) ∉ v.asIdeal ∧ D.MatchesAtFinite π ι ρ v

theorem matchesAway_iff :
    D.MatchesAway π ι ρ ↔ ∀ᶠ v : Vf in cofinite, D.MatchesAtFinite π ι ρ v := by
  have hp : ∀ᶠ v : Vf in cofinite, (p : 𝓞 K) ∉ v.asIdeal :=
    (finite_setOf_mem_asIdeal
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).compl_mem_cofinite
  exact ⟨fun h ↦ h.mono fun _ hv ↦ hv.2, fun h ↦ hp.and h⟩

open Classical in
theorem matchesAway_iff_of_equiv (π' : AutomorphicRepresentation.{0, 0} aux)
    (e : ∀ᶠ v in cofinite, Nonempty ((π.finite v).Equiv (π'.finite v))) :
    D.MatchesAway π ι ρ ↔ D.MatchesAway π' ι ρ := by
  rw [matchesAway_iff, matchesAway_iff]
  exact eventually_congr (e.mono fun v ⟨f⟩ ↦ D.matchesAtFinite_iff_of_equiv π ι ρ v π' f)

theorem matchesAway_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : TauCeti.SemidirectProduct.ContinuousLift.classOf ρ =
      TauCeti.SemidirectProduct.ContinuousLift.classOf σ) :
    D.MatchesAway π ι ρ ↔ D.MatchesAway π ι σ := by
  rw [matchesAway_iff, matchesAway_iff]
  exact eventually_congr (Eventually.of_forall fun v ↦
    D.matchesAtFinite_iff_of_classOf_eq π ι ρ v σ h)

/-- A finite exceptional set containing the infinite places and all places
above the coefficient prime, with the comparison holding outside the set. -/
structure Exceptional (S : Set (Place K)) : Prop where
  /-- Only finitely many places may be excluded. -/
  finite : S.Finite
  /-- The archimedean conditions are separate. -/
  arch : ∀ w : InfinitePlace K, Sum.inr w ∈ S
  /-- The de Rham condition replaces the unramified test above the coefficient prime. -/
  above : ∀ v : Vf, (p : 𝓞 K) ∈ v.asIdeal → Sum.inl v ∈ S
  /-- Each remaining place passes the full comparison. -/
  outside : ∀ v : Vf, Sum.inl v ∉ S → D.MatchesAtFinite π ι ρ v

variable {D π ι ρ} in
open Classical in
/-- Every place where the finite factor has no hyperspecial fixed vector
must be exceptional. -/
theorem Exceptional.ramified {S : Set (Place K)} (hs : D.Exceptional π ι ρ S)
    (h : ¬Representation.HasNonzeroHyperspecialFixedVector 𝒪[Fᵥ]
      ((π.finite v).comp (localCoordinates G Fᵥ).symm.toMulEquiv.toMonoidHom)) :
    Sum.inl v ∈ S :=
  Classical.byContradiction fun hn ↦
    h (MatchesAtFinite.hasNonzeroHyperspecialFixedVector D π ι ρ v (hs.outside v hn))

/-- The cofinite formulation is equivalent to excluding a single finite set of places. -/
theorem matchesAway_iff_exists_exceptional :
    D.MatchesAway π ι ρ ↔ ∃ S, D.Exceptional π ι ρ S := by
  constructor
  · intro h
    let bad := {v : Vf | ¬((p : 𝓞 K) ∉ v.asIdeal ∧ D.MatchesAtFinite π ι ρ v)}
    have hf : bad.Finite := h
    let S : Set (Place K) := (Sum.inl '' bad) ∪ Set.range Sum.inr
    have aux (v : Vf) (hv : Sum.inl v ∉ S) :
        (p : 𝓞 K) ∉ v.asIdeal ∧ D.MatchesAtFinite π ι ρ v :=
      Classical.byContradiction fun hn ↦ hv (Or.inl ⟨v, hn, rfl⟩)
    refine ⟨S, (hf.image _).union (Set.finite_range _), fun w ↦ Or.inr (Set.mem_range_self w),
      ?_, fun v hv ↦ (aux v hv).2⟩
    exact fun v hv ↦ Classical.byContradiction fun hn ↦ (aux v hn).1 hv
  · rintro ⟨S, hs⟩
    have hf : (Sum.inl ⁻¹' S).Finite := hs.finite.preimage Sum.inl_injective.injOn
    filter_upwards [hf.compl_mem_cofinite] with v hv
    exact ⟨fun h ↦ hv (hs.above v h), hs.outside v hv⟩

variable {D π ι ρ} in
/-- Enlarging the exceptional set preserves the comparison if it stays finite. -/
theorem Exceptional.mono {S T : Set (Place K)} (hs : D.Exceptional π ι ρ S)
    (h : S ⊆ T) (ht : T.Finite) : D.Exceptional π ι ρ T where
  finite := ht
  arch := fun w ↦ h (hs.arch w)
  above := fun v hv ↦ h (hs.above v hv)
  outside := fun v hv ↦ hs.outside v (fun x ↦ hv (h x))

end Presentation

end TauCeti.LanglandsDual
