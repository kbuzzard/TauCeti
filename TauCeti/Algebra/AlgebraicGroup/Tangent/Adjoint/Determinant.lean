/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Determinant
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Intertwining
import TauCeti.LinearAlgebra.Determinant.Quotient

/-!
# The adjoint determinant and the kernel of a differential

For a homomorphism to a commutative affine group, the induced map on Lie algebras
is invariant under conjugation. The action on its kernel has the same determinant
as the action on the entire Lie algebra. Applied to the projection from a Borel to
its torus quotient, this computes the determinant on the Lie algebra of the
unipotent radical without choosing coordinates on it.
-/

public noncomputable section

namespace Derivation

open TauCeti WithConv

attribute [local instance] adjointComodule

/-- A commutative affine group acts trivially on its Lie algebra. -/
@[simp]
theorem basePointsRepresentation_adjointComodule_of_isCocomm
    {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Coalgebra.IsCocomm R H]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (g : WithConv (H →ₐ[R] R)) :
    Comodule.basePointsRepresentation (H := H)
      (Module.Dual R (Bialgebra.CotangentSpace R H)) g = LinearMap.id := by
  ext x
  rw [Comodule.basePointsRepresentation_apply,
    AlgHom.adjointComodule_endOfPoint_eq_self_of_isCocomm]
  simp

variable {k H T : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommRing T] [HopfAlgebra k T]
  [Module.Finite k (Bialgebra.CotangentSpace k T)] [Coalgebra.IsCocomm k T]
  (φ : T →ₐc[k] H) (g : WithConv (H →ₐ[k] k))

/-- The adjoint determinant is computed on the Lie algebra of the kernel of any map to
a commutative affine group. No smoothness or surjectivity assumption on the map is needed. -/
theorem determinantGroupLike_adjoint_apply :
    ((Comodule.determinantGroupLike k H (Module.Dual k (Bialgebra.CotangentSpace k H))
      ).characterValue k g : k) =
      LinearMap.det (M := ↥(φ.dualCotangentIntertwiner.ker.toSubmodule))
        (φ.dualCotangentIntertwiner.ker.toRepresentation g) := by
  rw [← Comodule.detChar_basePointsRepresentation, Representation.coe_detChar_apply]
  let d := dualCotangentMap φ
  let W := φ.dualCotangentIntertwiner.ker.toSubmodule
  have := Module.Free.of_divisionRing k W
  have := Module.Free.of_divisionRing k (LinearMap.range d)
  have he : Function.Exact W.subtype d.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict]
    simp [W, d]
  refine (LinearMap.det_eq_det_mul_det_of_exact (M' := W) (M'' := LinearMap.range d)
    (i := W.subtype) (p := d.rangeRestrict) W.injective_subtype he
    d.surjective_rangeRestrict
    (f'' := LinearMap.id) (f' := φ.dualCotangentIntertwiner.ker.toRepresentation g)
    ?_ ?_).trans ?_
  · rfl
  · refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change dualCotangentMap φ (Comodule.basePointsRepresentation (H := H) _ g x) =
      dualCotangentMap φ x
    simp [BialgHom.dualCotangentMap_basePointsRepresentation]
  · rw [LinearMap.det_id, mul_one]

end Derivation
