/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue.BaseChange
public import TauCeti.NumberTheory.LocalField.CharacterValuation
public import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.NumberTheory.LocalField.RingHom.Basic
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Behavior of the character valuation under extension of the local field

A rational point pairs invariantly with conjugate characters after scalar extension.
Extending scalars again multiplies each valuation by the ramification index, so an
unramified extension preserves the values.
-/

public section

open ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti

variable {k H L M : Type*}

section LocalFields

variable [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The valuation of a rational point is invariant under the action on characters
of the Galois group of the splitting field. -/
theorem characterValuation_smul
    (x : WithConv (H →ₐ[k] k)) (σ : L ≃ₐ[k] L) (χ : _root_.GroupLike L (L ⊗[k] H)) :
    characterValuation L _ L (AlgHom.pointsBaseChange L x) (σ • χ) =
      characterValuation L _ L (AlgHom.pointsBaseChange L x) χ := by
  rw [characterValuation_apply, _root_.GroupLike.characterValue_smul_pointsBaseChange,
    characterValuation_apply]
  exact σ.toRingEquiv.normalizedValuation_unitsMap _

end LocalFields

section Tower

variable [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra k M] [Algebra L M] [IsScalarTower k L M]

/-- A further extension of the splitting field scales the valuation on characters by the
ramification index. In particular the valuation is unchanged in an unramified tower. -/
theorem characterValuation_pointsBaseChange_scalarTower (x : WithConv (H →ₐ[k] k)) :
    (characterValuation M _ M (AlgHom.pointsBaseChange M x)).comp
      (groupLikeScalarTowerHom (k := k) (L := L) (K := M) (A := H)) =
      characterValuation L _ L (AlgHom.pointsBaseChange L x) ^ ramificationIndex L M := by
  ext χ
  have : ValuativeExtension L M :=
    .of_continuous_algebraMap (algebraMap L M).continuous_of_isNonarchimedeanLocalField
  rw [MonoidHom.comp_apply, pow_apply, characterValuation_apply,
    _root_.GroupLike.characterValue_scalarTower_pointsBaseChange, normalizedValuation_algebraMap,
    characterValuation_apply]

end Tower

end TauCeti
