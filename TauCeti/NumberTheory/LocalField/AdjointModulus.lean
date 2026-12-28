/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Determinant
public import TauCeti.NumberTheory.LocalField.QuasiCharacter
import TauCeti.NumberTheory.LocalField.Units.ContinuousHom
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The square root of the absolute adjoint determinant

For an affine group over a nonarchimedean local field, evaluate the determinant
of the adjoint action, take the normalized absolute value and its positive square root.
For a Borel with torus quotient this is the factor in normalized induction. We show
that it can be calculated on the kernel of the differential of the projection, and
that the character is trivial on compact subgroups.
-/

public noncomputable section

namespace TauCeti

open WithConv Derivation
open scoped PointTopology

attribute [local instance] Derivation.adjointComodule

variable {k H T : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

variable (k H) in
/-- The positive square root of the normalized absolute value of the adjoint determinant. -/
def adjointModulusSqrt : WithConv (H →ₐ[k] k) →ₜ* ℂˣ :=
  let χ := Comodule.determinantGroupLike k H (Module.Dual k (Bialgebra.CotangentSpace k H))
  (normalizedAbsCpowCharacter k (1 / 2)).comp
    ⟨χ.characterValue k, χ.continuous_characterValue⟩

/-- On base points the complex character is given by a real square root. -/
theorem coe_adjointModulusSqrt_apply (g : WithConv (H →ₐ[k] k)) :
    (adjointModulusSqrt k H g : ℂ) =
      Real.sqrt ((normalizedAbsoluteValue k
        ((Comodule.determinantGroupLike k H (Module.Dual k (Bialgebra.CotangentSpace k H))
          ).characterValue k g : k) : ℚ≥0) : ℝ) := by
  let χ := Comodule.determinantGroupLike k H (Module.Dual k (Bialgebra.CotangentSpace k H))
  change (normalizedAbsCpowCharacter k (1 / 2) (χ.characterValue k g) : ℂ) = _
  rw [coe_normalizedAbsCpowCharacter_apply,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]

/-- For a commutative group the normalizing factor is trivial. -/
@[simp]
theorem adjointModulusSqrt_eq_one_of_isCocomm [Coalgebra.IsCocomm k H] :
    adjointModulusSqrt k H = 1 := by
  ext g
  rw [coe_adjointModulusSqrt_apply, ← Comodule.detChar_basePointsRepresentation,
    Representation.coe_detChar_apply]
  simp

/-- For a homomorphism to a commutative group we may take the adjoint determinant
on the Lie algebra of its kernel. -/
theorem coe_adjointModulusSqrt_apply_ker [CommRing T] [HopfAlgebra k T]
    [Module.Finite k (Bialgebra.CotangentSpace k T)] [Coalgebra.IsCocomm k T]
    (φ : T →ₐc[k] H) (g : WithConv (H →ₐ[k] k)) :
    (adjointModulusSqrt k H g : ℂ) =
      Real.sqrt ((normalizedAbsoluteValue k
        (LinearMap.det (M := ↥(φ.dualCotangentIntertwiner.ker.toSubmodule))
        (φ.dualCotangentIntertwiner.ker.toRepresentation g)) : ℚ≥0) : ℝ) := by
  rw [coe_adjointModulusSqrt_apply, determinantGroupLike_adjoint_apply φ]

/-- The square root of the modulus is trivial on any compact subgroup. -/
theorem adjointModulusSqrt_eq_one_of_isCompact {U : Subgroup (WithConv (H →ₐ[k] k))}
    (hU : IsCompact (U : Set (WithConv (H →ₐ[k] k)))) {g : WithConv (H →ₐ[k] k)} (hg : g ∈ U) :
    adjointModulusSqrt k H g = 1 := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let χ := Comodule.determinantGroupLike k H (Module.Dual k (Bialgebra.CotangentSpace k H))
  let f : WithConv (H →ₐ[k] k) →ₜ* kˣ := ⟨χ.characterValue k, χ.continuous_characterValue⟩
  have h : normalizedValuation k (f g) = 1 :=
    (f.comp (ContinuousMonoidHom.subgroupSubtype U)
      ).normalizedValuation_apply_eq_one_of_compactSpace ⟨g, hg⟩
  apply Units.ext
  change (normalizedAbsCpowCharacter k (1 / 2) (f g) : ℂ) = 1
  rw [coe_normalizedAbsCpowCharacter_apply_eq_zpow, h]
  simp

end TauCeti
