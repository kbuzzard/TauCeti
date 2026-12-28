/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Maximal tori at all embeddings inducing an infinite place

At an infinite place, choose a parametrized maximal
torus of the complex group at each embedding inducing the place. The
character lattice of the product has one factor per embedding. In
particular we keep both summands at a complex place, even when the
two weights are different. Both the tangent dimension and the rank of
the integral weight lattice are the rank of a single torus times the
multiplicity of the place.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_rank_baseChange` gives a common rank for
  maximal split tori over all algebras receiving the algebraic closure of the base field.
* `TauCeti.ArchimedeanTori` records a choice at each embedding inducing an infinite place.
* `TauCeti.ArchimedeanTori.tangentInclusion` is the induced Lie algebra homomorphism.
* `TauCeti.ArchimedeanTori.differential` embeds the weight lattice into the dual tangent space.
-/

public section

noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti

open TauCeti.Bialgebra

variable {K : Type} [Field K] (H : Type) [CommRing H] [HopfAlgebra K H]

/-- The geometric tangent space at the identity in the indicated embedding. -/
abbrev GeometricTangent {w : InfinitePlace K} (σ : w.EmbeddingAt) :=
  letI := σ.val.toAlgebra
  Derivation ℂ (ℂ ⊗[K] H) (CounitAlgebra ℂ (ℂ ⊗[K] H) ℂ)

variable [Algebra.FiniteType K H]

/-- A choice of maximal tori, one for each embedding inducing the place. -/
@[ext]
structure ArchimedeanTori (w : InfinitePlace K) where
  /-- The absolute rank. -/
  rank : ℕ
  /-- The torus in the corresponding complex group. -/
  torus : ∀ σ : w.EmbeddingAt,
    letI := σ.val.toAlgebra
    SplitMaximalTorus ℂ (CommHopfAlgCat.baseChange (K := ℂ) (_root_.CommHopfAlgCat.of K H)) rank

namespace ArchimedeanTori

/-- All embeddings inducing the place admit split maximal tori of one common rank. -/
instance instNonempty (w : InfinitePlace K) : Nonempty (ArchimedeanTori H w) := by
  obtain ⟨r, h⟩ := SplitMaximalTorus.exists_rank_baseChange
    (H := _root_.CommHopfAlgCat.of K H)
  exact ⟨r, fun σ ↦
    letI := σ.val.toAlgebra
    Classical.choice (h ℂ IsAlgClosed.lift)⟩

variable {H} {w : InfinitePlace K} (T : ArchimedeanTori H w)

local notation "J" => (ULift (Fin T.rank) : Type)
local notation "A" => MonoidAlgebra ℂ (Multiplicative (J →₀ ℤ))

/-- The tangent space of the torus in one summand. -/
abbrev LocalTangent := Derivation ℂ A (CounitAlgebra ℂ A ℂ)

/-- The tangent space of the product of the chosen tori. -/
abbrev Tangent := w.EmbeddingAt → T.LocalTangent

/-- Integral weights with their separate embedding labels. -/
abbrev Weight := w.EmbeddingAt → J →₀ ℤ

/-- The inclusion of each torus on tangent spaces. -/
def tangentInclusion (σ : w.EmbeddingAt) :
    letI := σ.val.toAlgebra
    T.LocalTangent →ₗ⁅ℂ⁆ GeometricTangent H σ :=
  letI := σ.val.toAlgebra
  derivationCompLieHom (B := ℂ) (T.torus σ).coordinateMap.hom

@[simp] theorem tangentInclusion_apply (σ : w.EmbeddingAt) (X : T.LocalTangent) :
    letI := σ.val.toAlgebra
    T.tangentInclusion σ X =
      derivationCompLieHom (B := ℂ) (T.torus σ).coordinateMap.hom X :=
  (rfl)

/-- The differential of the inclusion of the torus chosen at σ into the complex
group is injective on tangent spaces at the identity. -/
theorem tangentInclusion_injective (σ : w.EmbeddingAt) :
    Function.Injective (T.tangentInclusion σ) :=
  letI := σ.val.toAlgebra
  derivationCompLieHom_injective_of_surjective (B := ℂ)
    (T.torus σ).coordinateMap.hom (T.torus σ).surjective

/-- The integral weight lattice has rank equal to the rank of one torus times
the multiplicity of the place. It has two summands at a complex place. -/
theorem finrank_weight : Module.finrank ℤ T.Weight = w.mult * T.rank := by
  rw [w.finrank_embeddingAt_fun ℤ (J →₀ ℤ)]
  simp

/-- The complex dimension of the tangent space counts all embeddings above the place. -/
theorem finrank_tangent : Module.finrank ℂ T.Tangent = w.mult * T.rank := by
  rw [w.finrank_embeddingAt_fun ℂ T.LocalTangent]
  let e : T.LocalTangent ≃ₗ[ℂ] (J → ℂ) := SplitTorus.tangentLinearEquiv
  simp [e.finrank_eq]

/-- Differentiate an integral weight by adding the differentials of its
characters at all embeddings inducing the place. -/
def differential : T.Weight →+ Module.Dual ℂ T.Tangent where
  toFun m := ∑ᶠ σ : w.EmbeddingAt,
    (DiagonalizableGroup.characterToTangentDual ℂ ℂ
      (Additive.ofMul (Multiplicative.ofAdd (m σ)))).comp (LinearMap.proj σ)
  map_zero' := by simp
  map_add' m n := by
    simp only [Pi.add_apply, ofAdd_add, ofMul_mul, map_add, LinearMap.add_comp]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

/-- Each summand differentiates the character monomial in its own torus. -/
theorem differential_apply (m : T.Weight) (X : T.Tangent) :
    T.differential m X = ∑ᶠ σ : w.EmbeddingAt, CounitAlgebra.algEquivSelf ℂ A ℂ
      (X σ (MonoidAlgebra.single (.ofAdd (m σ)) 1)) := by
  let := Fintype.ofFinite w.EmbeddingAt
  simp only [differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.comp_apply,
    DiagonalizableGroup.characterToTangentDual_apply, toMul_ofMul, LinearMap.proj_apply]

/-- Evaluate a weight on a vector supported at just one embedding. -/
@[simp] theorem differential_single [DecidableEq w.EmbeddingAt] (m : T.Weight)
    (σ : w.EmbeddingAt) (X : T.LocalTangent) :
    T.differential m (Pi.single σ X) = CounitAlgebra.algEquivSelf ℂ A ℂ
      (X (MonoidAlgebra.single (.ofAdd (m σ)) 1)) := by
  rw [differential_apply, finsum_eq_single _ σ, Pi.single_eq_same]
  intro τ h
  rw [Pi.single_eq_of_ne h, zero_apply, map_zero]

/-- At a real place the differential uses just one embedding. -/
theorem differential_apply_of_isReal (hw : w.IsReal) (σ : w.EmbeddingAt)
    (m : T.Weight) (X : T.Tangent) :
    T.differential m X = CounitAlgebra.algEquivSelf ℂ A ℂ
      (X σ (MonoidAlgebra.single (.ofAdd (m σ)) 1)) := by
  rw [differential_apply, hw.finsum_embeddingAt σ]

/-- The two characters at a complex place contribute independently. -/
theorem differential_apply_of_isComplex (hw : w.IsComplex) (σ : w.EmbeddingAt)
    (m : T.Weight) (X : T.Tangent) :
    T.differential m X = CounitAlgebra.algEquivSelf ℂ A ℂ
        (X σ (MonoidAlgebra.single (.ofAdd (m σ)) 1)) +
      CounitAlgebra.algEquivSelf ℂ A ℂ
        (X σ.conjugate (MonoidAlgebra.single (.ofAdd (m σ.conjugate)) 1)) := by
  rw [differential_apply, hw.finsum_embeddingAt σ]

/-- The differential determines all weights separately, including both at a complex place. -/
theorem differential_injective : Function.Injective T.differential := by
  classical
  intro m n h
  funext σ
  ext i
  have e := DFunLike.congr_fun h (Pi.single σ (SplitTorus.tangentBasis i))
  simpa only [differential_single, SplitTorus.algEquivSelf_tangentBasis_single,
    toAdd_ofAdd, Int.cast_inj] using e

end ArchimedeanTori

end TauCeti
