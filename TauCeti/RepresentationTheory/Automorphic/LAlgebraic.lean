/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.AdelicPoints
public import TauCeti.RepresentationTheory.Automorphic.InfinitesimalWeight

/-!
# L-algebraic automorphic representations

The ordinary infinitesimal weight of each infinite factor must be the
differential of an algebraic character of a maximal torus. The local Lie
module criterion quantifies over coordinates and integral characters at
each place. For a complex place this tests both labels at once.
No regularity condition is imposed.

The torus and its differential are taken in the algebraic group itself,
so this condition sees the isogeny type of the group.

See Buzzard and Gee, The conjectural connections between automorphic representations
and Galois representations, Definitions 2.3.1 and 3.1.1.
-/

public section

noncomputable section

open NumberField
open scoped Manifold ContDiff

namespace TauCeti.AdelicPoints.AutomorphicRepresentation

open PointTopology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {K H : Type} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H] {d : AutomorphicData K H} (π : AutomorphicRepresentation d)

/-- The factor at an infinite place, with its Lie module structure over the complexified
Lie algebra of the local points. This specializes `π.infinity w` using classical
decidable equality on the finite places. Its body is available for computing the
carrier and action of an explicit factor. -/
@[expose] def infiniteFactor (w : InfinitePlace K) :
    TauCeti.GKModule.IrreducibleAdmissible
      ((Lie.complexAd 𝓘(ℝ, (d.models w).E) (InfiniteLocalPoints K H w)).comp
        (d.compactSubgroup w).subtype)
      (adelicSmoothFunctions.compactDifferential 𝓘(ℝ, (d.models w).E)
        (d.compactSubgroup w) 𝓘(ℝ, (d.models w).F)) :=
  open Classical in π.infinity w

/-- A particular labelled integral infinitesimal weight of the factor at `w`. -/
def HasWeightAt {w : InfinitePlace K} (c : WeightCoordinates d w)
    (m : c.tori.Weight) : Prop :=
  c.HasWeight (π.infiniteFactor w).V m

theorem hasWeightAt_iff {w : InfinitePlace K} (c : WeightCoordinates d w)
    (m : c.tori.Weight) :
    π.HasWeightAt c m ↔ c.HasWeight (π.infiniteFactor w).V m :=
  Iff.rfl

/-- An automorphic representation is L-algebraic if its Lie module at each
infinite place is L-algebraic. Both labels are tested at a complex place. -/
def IsLAlgebraic : Prop :=
  ∀ w, d.IsLAlgebraic w (π.infiniteFactor w).V

theorem isLAlgebraic_iff :
    π.IsLAlgebraic ↔ ∀ w, d.IsLAlgebraic w (π.infiniteFactor w).V :=
  Iff.rfl

/-- Integral weights at all infinite places, with coordinates and a verification on
each actual archimedean factor. The labels at a complex place are kept separate. -/
structure Weights where
  /-- Coordinates on the local Cartan subalgebra for each infinite place. -/
  coord : ∀ w, WeightCoordinates d w
  /-- The integral infinitesimal weights in these coordinates. -/
  weight : ∀ w, (coord w).tori.Weight
  /-- Each labelled tuple represents the infinitesimal character of that factor. -/
  valid : ∀ w, π.HasWeightAt (coord w) (weight w)

variable {π} {w : InfinitePlace K} {c : WeightCoordinates d w} {m n : c.tori.Weight}

/-- All integral representatives with these coordinates form one ordinary
Weyl orbit intersected with the character lattice. -/
theorem HasWeightAt.iff_weightClass_eq (h : π.HasWeightAt c m) :
    π.HasWeightAt c n ↔ c.weightClass m = c.weightClass n := by
  let := (π.infiniteFactor w).irreducible.nontrivial
  exact WeightCoordinates.HasWeight.iff_weightClass_eq h

/-- Simultaneous choices of integral infinitesimal weights at all infinite
places. Each weight retains its separate embedding labels. -/
theorem IsLAlgebraic.exists_weights (h : π.IsLAlgebraic) :
    ∃ (c : ∀ w, WeightCoordinates d w) (m : ∀ w, (c w).tori.Weight),
      ∀ w, π.HasWeightAt (c w) (m w) := by
  have he : ∀ w, ∃ (c : WeightCoordinates d w) (m : c.tori.Weight), π.HasWeightAt c m :=
    fun w ↦ (d.isLAlgebraic_iff w _).mp (h w)
  choose c m hm using he
  exact ⟨c, m, hm⟩

/-- Given a simultaneous choice of integral weights, the representation is L-algebraic. -/
theorem IsLAlgebraic.of_weights (c : ∀ w, WeightCoordinates d w)
    (m : ∀ w, (c w).tori.Weight) (h : ∀ w, π.HasWeightAt (c w) (m w)) :
    π.IsLAlgebraic :=
  fun w ↦ (d.isLAlgebraic_iff w _).mpr ⟨c w, m w, h w⟩

/-- L-algebraicity is exactly the existence of a simultaneous choice of labelled weights. -/
theorem nonempty_weights_iff (π : AutomorphicRepresentation d) :
    Nonempty π.Weights ↔ π.IsLAlgebraic := by
  constructor
  · rintro ⟨a⟩
    exact IsLAlgebraic.of_weights a.coord a.weight a.valid
  · intro h
    obtain ⟨c, m, hm⟩ := h.exists_weights
    exact ⟨c, m, hm⟩

variable {π' : AutomorphicRepresentation d}

/-- L-algebraicity only depends on the isomorphism classes of the Lie
modules at infinity. -/
theorem isLAlgebraic_congr
    (e : ∀ w, (π.infiniteFactor w).V ≃ₗ⁅ℂ,d.LocalLie w⁆ (π'.infiniteFactor w).V) :
    π.IsLAlgebraic ↔ π'.IsLAlgebraic :=
  forall_congr' fun w ↦ AutomorphicData.isLAlgebraic_iff_of_equiv (e w)

end TauCeti.AdelicPoints.AutomorphicRepresentation
