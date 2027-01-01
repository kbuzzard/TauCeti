/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Evaluation
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RegularFunction
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.LieModels

/-!
# The complexified analytic tangent space and the algebraic tangent space

An embedding inducing an infinite place gives a homomorphism from the
coordinate algebra after extension to the complex numbers to the smooth
functions on the local points. Differentiation at the identity therefore
maps the complexified Lie algebra to the algebraic tangent space at the
identity of this complex group. At complex places use both embeddings.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace.Completion
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace TauCeti.AdelicPoints.AutomorphicData

open PointTopology Lie TauCeti.Bialgebra GeneralLinear.ClosedImmersion

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d : AutomorphicData K H) {w : InfinitePlace K} (σ : w.EmbeddingAt)
  [Algebra K ℂ]

local notation "I" => 𝓘(ℝ, LieModels.E (d.lieModels w))
local notation "G" => InfiniteLocalPoints K H w
local notation "S" => C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯
local notation "A" => ℂ ⊗[K] H

/-- Evaluate the complexified coordinate algebra on the local points in the embedding `σ`. -/
def complexEval (hσ : algebraMap K ℂ = σ.val) : A →ₐ[ℂ] S := by
  letI := Algebra.compHom S (algebraMap K ℂ)
  letI : IsScalarTower K ℂ S := IsScalarTower.of_algebraMap_eq' rfl
  refine Algebra.TensorProduct.liftEquivRight K ℂ H S ?_
  let ev := d.embedding.smoothEval σ (fun x : G ↦ x) (d.lieModels w).isLieGroupAtlas.contMDiff
  refine { ev with commutes' := ?_ }
  intro a
  apply ContMDiffMap.ext
  intro g
  rw [IsScalarTower.algebraMap_apply K ℂ S, algebraMap_eq_complexSmoothConstants,
    complexSmoothConstants_apply]
  change ev (algebraMap K H a) g = algebraMap K ℂ a
  dsimp only [ev]
  rw [smoothEval_algebraMap, hσ]

variable (hσ : algebraMap K ℂ = σ.val)

@[simp]
theorem complexEval_tmul (z : ℂ) (a : H) (x : G) :
    d.complexEval σ hσ (z ⊗ₜ[K] a) x = z * extensionEmbeddingOf w σ.val (x a) := by
  let := Algebra.compHom S (algebraMap K ℂ)
  let : IsScalarTower K ℂ S := IsScalarTower.of_algebraMap_eq' rfl
  rw [complexEval, Algebra.TensorProduct.liftEquivRight_apply, Algebra.TensorProduct.lift_tmul,
    Algebra.ofId_apply, algebraMap_eq_complexSmoothConstants]
  change complexSmoothConstants z x *
    d.embedding.smoothEval σ (fun x : G ↦ x) (d.lieModels w).isLieGroupAtlas.contMDiff a x = _
  rw [smoothEval_apply, complexSmoothConstants_apply]

@[simp]
theorem complexEval_one (a : A) :
    d.complexEval σ hσ a 1 = Coalgebra.counit (R := ℂ) a := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]; rfl
  | tmul z a =>
    rw [complexEval_tmul, AlgHom.convOne_apply, extensionEmbeddingOf_algebraMap σ.property,
      TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, hσ, mul_comm]

local notation "L" => ℂ ⊗[ℝ] GroupLieAlgebra I G
local notation "C" => CounitAlgebra ℂ A ℂ

variable (w) in
private def atIdentity : S →ₐ[ℂ] ℂ where
  __ := ContMDiffMap.evalRingHom 1
  commutes' z := by
    change algebraMap ℂ S z 1 = algebraMap ℂ ℂ z
    simp

private theorem atIdentity_smul (a : A) (f : S) :
    (d.atIdentity w).toLinearMap (d.complexEval σ hσ a • f) =
      Coalgebra.counit (R := ℂ) a • (d.atIdentity w).toLinearMap f := by
  rw [AlgHom.toLinearMap_apply, smul_eq_mul, map_mul, AlgHom.toLinearMap_apply, smul_eq_mul]
  exact congrArg (· * d.atIdentity w f) (d.complexEval_one σ hσ a)

/-- Differentiate the regular functions in a specified embedding at the identity. -/
def complexTangent : L →ₗ[ℂ] Derivation ℂ A C :=
  ((d.complexEval σ hσ).tangentAtCounit (d.atIdentity w).toLinearMap
    (d.atIdentity_smul σ hσ)).comp (complexLeftInvariantDerivation I G).toLinearMap

/-- The comparison is given on all complexified regular functions by the
corresponding left-invariant derivation, evaluated at the identity. -/
theorem complexTangent_apply (X : L) (a : A) :
    CounitAlgebra.algEquivSelf ℂ A ℂ (d.complexTangent σ hσ X a) =
      complexLeftInvariantDerivation I G X (d.complexEval σ hσ a) 1 := by
  exact (d.complexEval σ hσ).algEquivSelf_tangentAtCounit_apply (d.atIdentity w).toLinearMap
    (d.atIdentity_smul σ hσ) (complexLeftInvariantDerivation I G X) a

/-- For a real tangent vector, the formula uses ordinary directional differentiation. -/
theorem complexTangent_one_tmul_apply (X : GroupLieAlgebra I G) (a : A) :
    CounitAlgebra.algEquivSelf ℂ A ℂ (d.complexTangent σ hσ (1 ⊗ₜ[ℝ] X) a) =
      mvfderiv I (d.complexEval σ hσ a) 1 (mulInvariantVectorField X 1) := by
  rw [complexTangent_apply, complexLeftInvariantDerivation_one_tmul_apply]

end TauCeti.AdelicPoints.AutomorphicData
