/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CartanTorus
public import TauCeti.RepresentationTheory.Automorphic.LAlgebraic
public import TauCeti.RepresentationTheory.Langlands.AtPrime
public import TauCeti.RepresentationTheory.Langlands.Identification

/-!
# The labelled comparison above p

The automorphic input consists of the integral infinitesimal characters of one
representation, transported to the character lattice of the absolute torus. A
Galois parameter must be de Rham and have the corresponding labelled Hodge–Tate
cocharacter class at every place above the coefficient prime.

We use Hodge–Tate weight +1 for the cyclotomic character. The weight-m space
uses eigenvalue χ_cyc^m before projection, equivalently the invariant twist −m,
and corresponds to filtration index −m. Compare Buzzard and Gee, Conjecture 3.2.1
and Remark 3.2.3.
-/

public section

noncomputable section

open TauCeti.AdelicPoints TauCeti.PointTopology

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {K : Type} [Field K] {G : ReductiveCommHopfAlgCat.{0} K} (D : Presentation G)

/-- A change of split coordinates and of the identifications at infinity acts on
the predicted cocharacters by one integral conjugating element per absolute label.
The same element works for every family of weights. -/
theorem exists_conj_transportedCocharacter (R : Type) [CommRing R]
    {c c' : ∀ w : NumberField.InfinitePlace K, ArchimedeanTori G.obj.obj w}
    (e : ∀ w, (c w).Reparametrization (c' w))
    (j : ∀ w τ, Labels.Identification D.absolute (c w) τ)
    (j' : ∀ w τ, Labels.Identification D.absolute (c' w) τ)
    (σ : AlgebraicClosure K →+* ℂ) :
    ∃ g : D.Points ℤ, ∀ m,
      D.weightCocharacter R (Labels.transportedWeight D.absolute j m σ) =
        DualCocharacter.conj (D.weightCocharacter R (Labels.transportedWeight D.absolute j'
          (fun w ↦ (e w).weights (m w)) σ)) (AlgHom.mapValue (Algebra.ofId ℤ R) g) := by
  obtain ⟨w, hw⟩ := Labels.exists_weyl_transportedWeight D.absolute j
    (fun v τ ↦ (j' v τ).pullback (e v)) σ
  obtain ⟨g, hg⟩ := D.exists_conj_weightCocharacter R w
  refine ⟨g, fun m ↦ ?_⟩
  rw [hw, hg, Labels.transportedWeight_pullback]

variable [NumberField K] {aux : AutomorphicData K G.obj.obj}
  (π : AutomorphicRepresentation.{0, 0} aux) {p : ℕ} [Fact p.Prime]
  (ι : ℂ ≃+* PadicAlgCl p) (ρ : D.Parameter (PadicAlgCl p))

/-- De Rhamness and equality of the labelled Hodge–Tate cocharacter classes
for the same family of integral infinitesimal characters at all places above `p`.
With HT(χ_cyc) = +1, take the χ_cyc^m eigencondition before projection, equivalently
invariants after twisting by −m. The filtration index for weight m is −m. -/
def MatchesAbovePrime : Prop :=
  ∃ (a : π.Weights) (j : ∀ w τ, Labels.Identification D.absolute (a.coord w).tori τ), ∀ v,
    D.AtP p ι ρ v (Labels.transportedWeight D.absolute j a.weight)

theorem matchesAbovePrime_iff :
    D.MatchesAbovePrime π ι ρ ↔
      ∃ (a : π.Weights) (j : ∀ w τ, Labels.Identification D.absolute (a.coord w).tori τ), ∀ v,
        D.AtP p ι ρ v (Labels.transportedWeight D.absolute j a.weight) :=
  Iff.rfl

/-- Only the Weyl orbit of the transported weight enters the comparison.
Torus conjugacy supplies an identification at each label. Changing any of these
identifications preserves the comparison. -/
theorem matchesAbovePrime_iff_forall_identification :
    D.MatchesAbovePrime π ι ρ ↔
      ∃ a : π.Weights,
        ∀ (j : ∀ w τ, Labels.Identification D.absolute (a.coord w).tori τ) v,
          D.AtP p ι ρ v (Labels.transportedWeight D.absolute j a.weight) := by
  constructor
  · rintro ⟨a, j, h⟩
    refine ⟨a, fun j' v ↦ (D.atP_iff_of_weyl p ι ρ v ?_).mp (h v)⟩
    intro σ
    obtain ⟨w, hw⟩ := Labels.exists_weyl_transportedWeight D.absolute j j' σ
    exact ⟨w, hw a.weight⟩
  · rintro ⟨a, h⟩
    let j := fun w τ ↦
      Classical.choice (Labels.nonempty_identification D.absolute (a.coord w).tori τ)
    exact ⟨a, j, h j⟩

/-- Once the Cartan subalgebras are fixed, the test may be made using any
compatible family of geometric tori. At each infinite place the same integral
representative works for all the labels, after transport to the new coordinates. -/
theorem matchesAbovePrime_iff_forall_coordinates :
    D.MatchesAbovePrime π ι ρ ↔
      ∃ c : ∀ w, WeightCoordinates aux w,
        ∀ c' : ∀ w, WeightCoordinates aux w, (∀ w, (c w).cartan = (c' w).cartan) →
        ∃ m : ∀ w, (c' w).tori.Weight, (∀ w, π.HasWeightAt (c' w) (m w)) ∧
          ∀ (j : ∀ w τ, Labels.Identification D.absolute (c' w).tori τ) v,
            D.AtP p ι ρ v (Labels.transportedWeight D.absolute j m) := by
  rw [matchesAbovePrime_iff_forall_identification]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.coord, fun c' h ↦ ?_⟩
    let e := fun w ↦ Classical.choice ((a.coord w).nonempty_reparametrization (c' w) (h w))
    refine ⟨fun w ↦ (e w).weights (a.weight w), fun w ↦ ?_, fun j v ↦ ?_⟩
    · rw [π.hasWeightAt_iff]
      exact (WeightCoordinates.hasWeight_iff_of_cartan_eq (e w)
        (π.infiniteFactor w).V (h w) _).mp ((π.hasWeightAt_iff _ _).mp (a.valid w))
    · rw [← funext (Labels.transportedWeight_pullback D.absolute a.weight j e)]
      exact ha _ v
  · rintro ⟨c, h⟩
    obtain ⟨m, hm, hv⟩ := h c (fun _ ↦ rfl)
    exact ⟨⟨c, m, hm⟩, hv⟩

/-- The condition above the coefficient prime is invariant under simultaneous
conjugation of the Galois parameter by a point of the connected dual. -/
theorem matchesAbovePrime_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : SemidirectProduct.ContinuousLift.classOf ρ = SemidirectProduct.ContinuousLift.classOf σ) :
    D.MatchesAbovePrime π ι ρ ↔ D.MatchesAbovePrime π ι σ :=
  exists_congr fun a ↦ exists_congr fun j ↦ forall_congr' fun v ↦
    D.atP_iff_of_classOf_eq p ι ρ v σ h (Labels.transportedWeight D.absolute j a.weight)

variable {D π ι ρ}

/-- An isomorphism of the Lie modules at each infinite place preserves the
labelled comparison, using the same integral weights, identifications and Galois models. -/
theorem MatchesAbovePrime.map {π' : AutomorphicRepresentation.{0, 0} aux}
    (h : D.MatchesAbovePrime π ι ρ)
    (e : ∀ w, (π.infiniteFactor w).V ≃ₗ⁅ℂ,aux.LocalLie w⁆ (π'.infiniteFactor w).V) :
    D.MatchesAbovePrime π' ι ρ := by
  obtain ⟨a, j, ha⟩ := h
  refine ⟨⟨a.coord, a.weight, ?_⟩, j, ha⟩
  intro w
  rw [π'.hasWeightAt_iff]
  exact (WeightCoordinates.HasWeight.congr (e w)).mp ((π.hasWeightAt_iff _ _).mp (a.valid w))

/-- The weight data in a successful comparison witness L-algebraicity. -/
theorem MatchesAbovePrime.isLAlgebraic (h : D.MatchesAbovePrime π ι ρ) : π.IsLAlgebraic := by
  obtain ⟨a, _⟩ := h
  exact π.nonempty_weights_iff.mp ⟨a⟩

end TauCeti.LanglandsDual.Presentation
