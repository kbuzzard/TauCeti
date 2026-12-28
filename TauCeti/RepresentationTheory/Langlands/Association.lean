/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AbovePrime
public import TauCeti.RepresentationTheory.Langlands.AbovePrime.Prolongation
public import TauCeti.RepresentationTheory.Langlands.RealPacket
public import TauCeti.RepresentationTheory.Langlands.UnramifiedComparison

/-!
# Galois representations associated to L-algebraic automorphic representations

A continuous Galois section is associated to an automorphic representation
when the unramified, de Rham and real comparisons hold simultaneously.
At a real place, packet membership is given by the quotient of a normalized
induction from a discrete parameter. It is tested on the given infinite factor.

We use geometric Frobenius. The cyclotomic character has Hodge–Tate weight +1
and filtration jump −1. The labelled comparison is equality of conjugacy
classes of cocharacters of the connected dual group.

## References

* K. Buzzard and T. Gee, [The conjectural connections between automorphic representations and
  Galois representations](https://arxiv.org/abs/1009.0785), Conjecture 3.2.1.
-/

public section

noncomputable section

open NumberField TauCeti.AdelicPoints TauCeti.PointTopology TauCeti.GaloisRep
open TauCeti.Langlands TauCeti.SemidirectProduct TauCeti.GlobalNumberFields

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {K : Type} [Field K] [NumberField K] {G : ReductiveCommHopfAlgCat.{0} K}
  (D : Presentation G) {aux : AutomorphicData K G.obj.obj}
  (π : AutomorphicRepresentation.{0, 0} aux)

section Real

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  (ι : ℂ ≃+* R) (ρ : D.Parameter R)

/-- At every real place and every complex conjugation over it, a parameter whose
packet contains the infinite factor must give the involution of the section. -/
def MatchesRealPlaces : Prop :=
  ∀ v c (hc : IsComplexConjugation v c), ∃ r : D.RealParameter c,
    RealInduction.InPacket π D hc r ∧ D.MatchesReal ι ρ r

theorem matchesRealPlaces_iff_of_classOf_eq (σ : D.Parameter R)
    (h : ContinuousLift.classOf ρ = ContinuousLift.classOf σ) :
    D.MatchesRealPlaces π ι ρ ↔ D.MatchesRealPlaces π ι σ :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    exists_congr fun r ↦ and_congr_right fun _ ↦ D.matchesReal_iff_of_classOf_eq ι ρ σ h r

theorem matchesRealPlaces_of_isTotallyComplex [IsTotallyComplex K] :
    D.MatchesRealPlaces π ι ρ :=
  fun v _ hc ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr
    (IsTotallyComplex.isComplex v) hc.isReal).elim

theorem MatchesRealPlaces.exists_parameter (h : D.MatchesRealPlaces π ι ρ)
    (v : InfinitePlace K) (hv : v.IsReal) :
    ∃ c, ∃ hc : IsComplexConjugation v c, ∃ r : D.RealParameter c,
      RealInduction.InPacket π D hc r ∧ D.MatchesReal ι ρ r := by
  obtain ⟨c, hc⟩ := exists_isComplexConjugation hv
  exact ⟨c, hc, h v c hc⟩

/-- It is enough to choose one complex conjugation at each real place.
For each other choice transport the real parameter, its membership in the
packet of the infinite factor and the equality of involution classes together. -/
theorem matchesRealPlaces_iff_exists_parameter :
    D.MatchesRealPlaces π ι ρ ↔
      ∀ v : InfinitePlace K, v.IsReal →
        ∃ c, ∃ hc : IsComplexConjugation v c, ∃ r : D.RealParameter c,
          RealInduction.InPacket π D hc r ∧ D.MatchesReal ι ρ r := by
  refine ⟨fun h ↦ h.exists_parameter _ _ _ _, fun h v d hd ↦ ?_⟩
  obtain ⟨c, hc, r, hp, hr⟩ := h v hd.isReal
  obtain ⟨σ, rfl⟩ := isConj_iff.mp (hc.isConj hd)
  let g : D.LGroup ℂ := SemidirectProduct.inr σ
  exact ⟨r.conjugate g, hp.of_relabel hd g (fun z ↦ (r.conjugate_weil g z).symm),
    (D.matchesReal_conjugate_iff ι ρ r g).mpr hr⟩

variable {D π ι ρ}

/-- At the real places, a quotient of the given infinite factors works with the
same Weil parameters and conjugating elements. -/
theorem MatchesRealPlaces.map {π' : AutomorphicRepresentation.{0, 0} aux}
    (h : D.MatchesRealPlaces π ι ρ)
    (q : ∀ w, (π.infiniteFactor w).rep.Hom (π'.infiniteFactor w).rep)
    (hq : ∀ w, Function.Surjective (q w)) : D.MatchesRealPlaces π' ι ρ := by
  intro w c hc
  obtain ⟨r, hr, hρ⟩ := h w c hc
  exact ⟨r, hr.map (q w) (hq w), hρ⟩

end Real

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) (ρ : D.Parameter (PadicAlgCl p))

/-- The Galois representation ρ is associated to π in the sense of Buzzard–Gee,
Conjecture 3.2.1. The same coefficient isomorphism is used at every place. -/
def IsAssociated : Prop :=
  D.MatchesAway π ι ρ ∧ D.MatchesAbovePrime π ι ρ ∧ D.MatchesRealPlaces π ι ρ

theorem isAssociated_iff :
    D.IsAssociated π ι ρ ↔
      D.MatchesAway π ι ρ ∧ D.MatchesAbovePrime π ι ρ ∧ D.MatchesRealPlaces π ι ρ :=
  Iff.rfl

open IsDedekindDomain Filter in
open scoped NumberField in
/-- It suffices to use one prescribed prolongation per finite place and one
complex conjugation per real place. At a place above p all labels are still
tested. The identification of the absolute character lattice is shared by
the transports to every place above p. -/
theorem isAssociated_iff_at
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K))
    (c : ∀ v : InfinitePlace K, v.IsReal → Field.absoluteGaloisGroup K)
    (hc : ∀ v h, IsComplexConjugation v (c v h)) :
    D.IsAssociated π ι ρ ↔
      (∀ᶠ v in cofinite, D.MatchesAtFiniteWith π ι ρ v (e v)) ∧
      (∃ (a : π.Weights) (j : ∀ w τ, Labels.Identification D.absolute (a.coord w).tori τ),
        ∀ v, D.AtPWith p ι ρ v (Labels.transportedWeight D.absolute j a.weight) (e v.val)) ∧
      ∀ v h, ∃ r : D.RealParameter (c v h),
        RealInduction.InPacket π D (hc v h) r ∧ D.MatchesReal ι ρ r := by
  rw [isAssociated_iff, matchesAway_iff, matchesAbovePrime_iff]
  refine and_congr (eventually_congr (Eventually.of_forall fun v ↦
    D.matchesAtFinite_iff_at π ι ρ v (e v))) (and_congr ?_ ?_)
  · exact exists_congr fun a ↦ exists_congr fun j ↦ forall_congr' fun v ↦
      D.atP_iff_at p ι ρ v _ (Labels.transportedWeight_comp D.absolute j a.weight) (e v.val)
  · exact ⟨fun h v hv ↦ h v _ (hc v hv), fun h ↦
      (D.matchesRealPlaces_iff_exists_parameter π ι ρ).mpr fun v hv ↦
        ⟨c v hv, hc v hv, h v hv⟩⟩

/-- Association to the given automorphic representation depends only on the
conjugacy class of the Galois section. -/
theorem isAssociated_iff_of_classOf_eq (σ : D.Parameter (PadicAlgCl p))
    (h : ContinuousLift.classOf ρ = ContinuousLift.classOf σ) :
    D.IsAssociated π ι ρ ↔ D.IsAssociated π ι σ :=
  and_congr (D.matchesAway_iff_of_classOf_eq π ι ρ σ h)
    (and_congr (D.matchesAbovePrime_iff_of_classOf_eq π ι ρ σ h)
      (D.matchesRealPlaces_iff_of_classOf_eq π ι ρ σ h))

open Classical Filter in
/-- Association is invariant under isomorphisms of the factors at infinity
and at almost all finite places. No condition on the reference vectors is needed. -/
theorem isAssociated_iff_of_equiv (π' : AutomorphicRepresentation.{0, 0} aux)
    (q : ∀ w, (π.infiniteFactor w).rep.Hom (π'.infiniteFactor w).rep)
    (hq : ∀ w, Function.Bijective (q w))
    (e : ∀ᶠ v in cofinite, Nonempty ((π.finite v).Equiv (π'.finite v))) :
    D.IsAssociated π ι ρ ↔ D.IsAssociated π' ι ρ := by
  rw [isAssociated_iff, isAssociated_iff]
  refine and_congr (D.matchesAway_iff_of_equiv π ι ρ π' e) (and_congr ?_ ?_)
  · let f w := LieModuleEquiv.ofBijective (q w).toLieModuleHom (hq w)
    exact ⟨fun h ↦ h.map f, fun h ↦ h.map (fun w ↦ (f w).symm)⟩
  · exact ⟨fun h ↦ h.map q (fun w ↦ (hq w).surjective),
      fun h ↦ h.map (fun w ↦ (q w).inverse (hq w))
        (fun w ↦ ((q w).inverse_bijective (hq w)).surjective)⟩

theorem isAssociated_iff_exists_exceptional :
    D.IsAssociated π ι ρ ↔ ∃ S, D.Exceptional π ι ρ S ∧
      D.MatchesAbovePrime π ι ρ ∧ D.MatchesRealPlaces π ι ρ := by
  rw [isAssociated_iff, matchesAway_iff_exists_exceptional, exists_and_right]

/-- The exceptional set away from p may be enlarged by any prescribed finite
set. Neither the labelled comparisons above p nor the tests at real places
are relaxed by this enlargement. -/
theorem isAssociated_iff_exists_exceptional_superset {T : Set (Place K)} (hT : T.Finite) :
    D.IsAssociated π ι ρ ↔ ∃ S, T ⊆ S ∧ D.Exceptional π ι ρ S ∧
      D.MatchesAbovePrime π ι ρ ∧ D.MatchesRealPlaces π ι ρ := by
  rw [isAssociated_iff_exists_exceptional]
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨S ∪ T, Set.subset_union_right, hS.mono Set.subset_union_left (hS.finite.union hT), h⟩
  · rintro ⟨S, _, h⟩
    exact ⟨S, h⟩

theorem isAssociated_iff_of_isTotallyComplex [IsTotallyComplex K] :
    D.IsAssociated π ι ρ ↔ D.MatchesAway π ι ρ ∧ D.MatchesAbovePrime π ι ρ := by
  rw [isAssociated_iff, and_iff_left (D.matchesRealPlaces_of_isTotallyComplex π ι ρ)]

variable {D π ι ρ}

/-- The labelled comparison supplies integral infinitesimal weights. -/
theorem IsAssociated.isLAlgebraic (h : D.IsAssociated π ι ρ) : π.IsLAlgebraic :=
  h.2.1.isLAlgebraic

end TauCeti.LanglandsDual.Presentation
