/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Infinitesimal
public import TauCeti.NumberTheory.NumberField.InfinitePlace.MaximalTorus
public import TauCeti.RepresentationTheory.Automorphic.ComplexTangent

/-!
# Integral infinitesimal weights at an infinite place

A choice of coordinates must identify the centre and a Cartan subalgebra
of the derived Lie algebra with the tangent space of the product of the
geometric tori. The identification is required to commute with the two
differentials into the algebraic Lie algebra, in every embedding. This
fixes the integral lattice inside the space of infinitesimal parameters.

For each integral character we keep the central coordinate and the ordinary
Weyl orbit of the derived coordinate. On a nonzero module a single such
class accounts for all integral representatives, if there are any.
-/

public section

noncomputable section

open NumberField LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.AdelicPoints

open PointTopology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {K H : Type} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d : AutomorphicData K H) (w : InfinitePlace K)

namespace AutomorphicData

/-- The complexified real Lie algebra of the points at `w`. -/
abbrev LocalLie :=
  ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, (d.lieModels w).E) (InfiniteLocalPoints K H w)

variable {w} in
/-- The differential into the labelled geometric Lie algebra. -/
def tangentAtEmbedding (σ : w.EmbeddingAt) : d.LocalLie w →ₗ[ℂ] GeometricTangent H σ :=
  letI := σ.val.toAlgebra
  d.complexTangent σ rfl

variable {w} in
theorem tangentAtEmbedding_def (σ : w.EmbeddingAt) :
    d.tangentAtEmbedding σ = (letI := σ.val.toAlgebra; d.complexTangent σ rfl) :=
  (rfl)

end AutomorphicData

variable [Algebra.FiniteType K H]

local notation "L" => d.LocalLie w
local notation "Z" => center ℂ L

/-- Coordinates for the infinitesimal weight, with the actual character lattice
of the group. The centre need not be split off at the level of the lattice. -/
structure WeightCoordinates where
  /-- Reductivity of the complexified Lie algebra. -/
  [reductive : HasCentralRadical ℂ L]
  /-- A Cartan subalgebra of the derived Lie algebra. -/
  cartan : LieSubalgebra ℂ (derivedSeries ℂ L 1)
  [isCartan : cartan.IsCartanSubalgebra]
  /-- The geometric tori in the complex algebraic groups. -/
  tori : ArchimedeanTori H w
  /-- Tangent coordinates on the torus. -/
  tangent : (Z × cartan) ≃ₗ[ℂ] tori.Tangent
  /-- In the ambient Lie algebra the tangent coordinates are exactly those obtained by
  differentiating regular functions in each of the specified embeddings. -/
  commutes : ∀ (z : Z) (x : cartan) (σ : w.EmbeddingAt),
    tori.tangentInclusion σ (tangent (z, x) σ) =
      d.tangentAtEmbedding σ (z.val + x.val.val)

attribute [instance] WeightCoordinates.isCartan

namespace WeightCoordinates

variable {d w} (c : WeightCoordinates d w)

/-- The tangent coordinates are forced by the comparison in the ambient groups. -/
theorem tangent_unique (t : (Z × c.cartan) ≃ₗ[ℂ] c.tori.Tangent)
    (ht : ∀ (z : Z) (x : c.cartan) (σ : w.EmbeddingAt), c.tori.tangentInclusion σ (t (z, x) σ) =
      d.tangentAtEmbedding σ (z.val + x.val.val)) : t = c.tangent := by
  apply LinearEquiv.ext
  rintro ⟨z, x⟩
  funext σ
  apply c.tori.tangentInclusion_injective σ
  rw [ht, c.commutes]

/-- The actual character lattice in central and derived coordinates. -/
def latticeMap :
    c.tori.Weight →+ (Module.Dual ℂ Z × Module.Dual ℂ c.cartan) where
  toFun m :=
    let f := (c.tori.differential m).comp c.tangent.toLinearMap
    (f.comp (.inl ℂ _ _), f.comp (.inr ℂ _ _))
  map_zero' := by simp
  map_add' m n := by simp [LinearMap.add_comp]

/-- Evaluation on a pair is the sum of the two coordinate evaluations. -/
theorem latticeMap_apply (m : c.tori.Weight) (z : Z) (x : c.cartan) :
    (c.latticeMap m).1 z + (c.latticeMap m).2 x =
      c.tori.differential m (c.tangent (z, x)) := by
  change c.tori.differential m (c.tangent (z, 0)) +
    c.tori.differential m (c.tangent (0, x)) = _
  rw [← map_add, ← map_add]
  simp

/-- The two coordinates together recover the integral weight, with all its labels. -/
theorem latticeMap_injective : Function.Injective c.latticeMap := by
  intro m n h
  apply c.tori.differential_injective
  apply LinearMap.ext
  intro t
  obtain ⟨⟨z, x⟩, rfl⟩ := c.tangent.surjective t
  rw [← c.latticeMap_apply, ← c.latticeMap_apply, h]

/-- The central infinitesimal character and ordinary Weyl orbit of the derived
weight. The pair comes from one integral character of the actual torus. -/
def weightClass (m : c.tori.Weight) :
    letI := c.reductive
    Module.Dual ℂ Z × MulAction.orbitRel.Quotient
      (IsKilling.rootSystem c.cartan).weylGroup (Module.Dual ℂ c.cartan) :=
  letI := c.reductive
  ((c.latticeMap m).1, Quotient.mk _ (c.latticeMap m).2)

/-- Two integral characters have the same class precisely when the central
coordinates agree and one Weyl element transports the derived coordinate. -/
theorem weightClass_eq_iff (m n : c.tori.Weight) :
    letI := c.reductive
    c.weightClass m = c.weightClass n ↔ (c.latticeMap m).1 = (c.latticeMap n).1 ∧
      ∃ g : (IsKilling.rootSystem c.cartan).weylGroup,
        g • (c.latticeMap m).2 = (c.latticeMap n).2 := by
  let := c.reductive
  refine Prod.ext_iff.trans (and_congr Iff.rfl ?_)
  exact eq_comm.trans (Quotient.eq.trans
    (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff))

variable (M : Type*) [AddCommGroup M] [Module ℂ M]
  [LieRingModule (d.LocalLie w) M] [LieModule ℂ (d.LocalLie w) M]

/-- The ordinary infinitesimal weight is the differential of the indicated
character, including both labels at a complex place. Use any positive system,
with the corresponding shift by the Weyl vector. -/
def HasWeight (m : c.tori.Weight) : Prop :=
  letI := c.reductive
  ∀ b, HasInfinitesimalWeight b M (c.latticeMap m).1 (c.latticeMap m).2

theorem hasWeight_iff (m : c.tori.Weight) :
    letI := c.reductive
    c.HasWeight M m ↔
      ∀ b, HasInfinitesimalWeight b M (c.latticeMap m).1 (c.latticeMap m).2 :=
  Iff.rfl

/-- One may compute the infinitesimal character using any fixed positive system. -/
theorem hasWeight_iff_of_base (m : c.tori.Weight) :
    letI := c.reductive
    ∀ b : (IsKilling.rootSystem c.cartan).Base,
      c.HasWeight M m ↔ HasInfinitesimalWeight b M (c.latticeMap m).1 (c.latticeMap m).2 :=
  letI := c.reductive
  fun b ↦ forall_hasInfinitesimalWeight_iff M _ _ b

variable {c M}

/-- The integral representatives are exactly those in the corresponding
ordinary Weyl orbit. -/
theorem HasWeight.iff_weightClass_eq [Nontrivial M] {m n : c.tori.Weight} (h : c.HasWeight M m) :
    c.HasWeight M n ↔ c.weightClass m = c.weightClass n := by
  let := c.reductive
  obtain ⟨b⟩ := (IsKilling.rootSystem c.cartan).nonempty_base
  rw [c.hasWeight_iff_of_base M n b, c.weightClass_eq_iff]
  exact (h b).iff_exists_smul_eq

/-- Isomorphic Lie modules have the same integral representatives. -/
theorem HasWeight.congr {N : Type*} [AddCommGroup N] [Module ℂ N] [LieRingModule L N]
    [LieModule ℂ L N] (e : M ≃ₗ⁅ℂ,L⁆ N) {m : c.tori.Weight} :
    c.HasWeight M m ↔ c.HasWeight N m :=
  letI := c.reductive
  forall_congr' fun _ ↦ e.hasInfinitesimalWeight_iff

end WeightCoordinates

namespace AutomorphicData

variable (M : Type*) [AddCommGroup M] [Module ℂ M]
  [LieRingModule (d.LocalLie w) M] [LieModule ℂ (d.LocalLie w) M]

/-- Local L-algebraicity in the sense of Buzzard–Gee, Definition 2.3.1.
For a complex place the single weight has both embedding labels. We use the
infinitesimal character criterion and do not require a Langlands parameter.
For the zero Lie module every character satisfies the equations. -/
def IsLAlgebraic : Prop :=
  ∃ (c : WeightCoordinates d w) (m : c.tori.Weight), c.HasWeight M m

theorem isLAlgebraic_iff :
    d.IsLAlgebraic w M ↔ ∃ (c : WeightCoordinates d w) (m : c.tori.Weight), c.HasWeight M m :=
  Iff.rfl

variable {d w M}

/-- The integrality test is invariant under a Lie module isomorphism. -/
theorem isLAlgebraic_iff_of_equiv {N : Type*} [AddCommGroup N] [Module ℂ N]
    [LieRingModule (d.LocalLie w) N] [LieModule ℂ (d.LocalLie w) N] (e : M ≃ₗ⁅ℂ,d.LocalLie w⁆ N) :
    d.IsLAlgebraic w M ↔ d.IsLAlgebraic w N :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ WeightCoordinates.HasWeight.congr e

end AutomorphicData

end TauCeti.AdelicPoints
