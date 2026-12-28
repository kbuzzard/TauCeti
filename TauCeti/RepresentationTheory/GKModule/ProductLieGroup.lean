/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Pi
public import TauCeti.Algebra.Lie.Pi.BaseChange
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Lie.Adjoint.Pi
public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct

/-!
# The product of the pairs at infinity

For a finite product of real Lie groups with given subgroups, identify
the complexified Lie algebra and the product subgroup with the products of
the corresponding local objects. The adjoint actions agree. This supplies
the maps used to tensor the local modules at the infinite places.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.Lie

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (A : Type*) [CommRing A] [Algebra 𝕜 A]
  {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) (minSmoothness 𝕜 3) (G i)]

local notation "J" => ModelWithCorners.pi I

/-- Scalar extension of the real Lie algebra of a product. -/
def baseChangeGroupLieAlgebraPiEquiv :
    (A ⊗[𝕜] GroupLieAlgebra J (∀ i, G i)) ≃ₗ⁅A⁆ ∀ i, A ⊗[𝕜] GroupLieAlgebra (I i) (G i) :=
  ((groupLieAlgebraPiEquiv I G).baseChange A).trans
    (LieAlgebra.Pi.baseChangeEquiv 𝕜 A _)

@[simp]
theorem baseChangeGroupLieAlgebraPiEquiv_tmul (c : A) (X : GroupLieAlgebra J (∀ i, G i)) (i : ι) :
    baseChangeGroupLieAlgebraPiEquiv A I G (c ⊗ₜ[𝕜] X) i =
      c ⊗ₜ[𝕜] groupLieAlgebraPiEquiv I G X i := by
  rw [baseChangeGroupLieAlgebraPiEquiv, LieEquiv.trans_apply, LieEquiv.baseChange_tmul,
    LieAlgebra.Pi.baseChangeEquiv_tmul]

/-- After extending scalars, a single coordinate still acts through the
differential of the corresponding factor inclusion. -/
@[simp]
theorem baseChangeGroupLieAlgebraPiEquiv_symm_single_tmul [DecidableEq ι] (i : ι)
    (c : A) (X : GroupLieAlgebra (I i) (G i)) :
    (baseChangeGroupLieAlgebraPiEquiv A I G).symm (Pi.single i (c ⊗ₜ[𝕜] X)) =
      c ⊗ₜ[𝕜] (MonoidHom.mulSingle G i).groupLieAlgebraMap (I i) J X := by
  rw [baseChangeGroupLieAlgebraPiEquiv, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieAlgebra.Pi.baseChangeEquiv_symm_single_tmul, LieEquiv.baseChange_symm,
    LieEquiv.baseChange_tmul, groupLieAlgebraPiEquiv_symm_single]

end

end TauCeti.Lie

namespace TauCeti

open Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners ℝ (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) ∞ (G i)]

local notation "J" => ModelWithCorners.pi I

@[simp]
theorem Lie.baseChangeGroupLieAlgebraPiEquiv_complexAd (g : ∀ i, G i)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra J (∀ i, G i)) (i : ι) :
    baseChangeGroupLieAlgebraPiEquiv ℂ I G (complexAd J (∀ i, G i) g X) i =
      complexAd (I i) (G i) (g i) (baseChangeGroupLieAlgebraPiEquiv ℂ I G X i) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    simp only [complexAd_tmul, baseChangeGroupLieAlgebraPiEquiv_tmul,
      groupLieAlgebraPiEquiv_tangentAd]
  | add X Y hX hY => simp only [map_add, Pi.add_apply, hX, hY]

namespace GKModule.ProductHom

variable (K : ∀ i, Subgroup (G i))

/-- The canonical product identification for tensoring modules. -/
@[expose, simps compact lie]
def ofLieGroups : ProductHom
    ((complexAd J (∀ i, G i)).comp (Subgroup.pi Set.univ K).subtype)
    (fun i ↦ (complexAd (I i) (G i)).comp (K i).subtype) where
  compact := (Subgroup.piEquiv K).toMonoidHom
  lie := (baseChangeGroupLieAlgebraPiEquiv ℂ I G).toLieHom
  map_ad g X i := by simp

end GKModule.ProductHom

end TauCeti
