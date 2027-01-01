/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
public import TauCeti.RepresentationTheory.Automorphic.Factored
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.LieModels
public import TauCeti.RepresentationTheory.GKModule.ProductLieGroup
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected

/-!
# Automorphic representations on the adelic points of an affine algebraic group

For a group over a number field, use the local points of the same group
at all places and the rational diagonal in its adelic points. Each real
Lie structure comes from the closed immersion used to define the height.
The compact Lie groups carry the embedded subgroup structure. At finite
places use the restricted product for the chosen integral model.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped ContDiff Manifold NumberField TensorProduct RestrictedProduct

namespace TauCeti.AdelicPoints

open PointTopology Lie adelicSmoothFunctions
open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

universe u a
variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (d : AutomorphicData K H)

/-- An automorphic representation of the adelic points with its local factors.
Their tensor is required to occur as a subquotient of automorphic forms. -/
abbrev AutomorphicRepresentation := open Classical in
  FactoredRepresentation.{a, a} (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) d.height
    (GKModule.ProductHom.ofLieGroups (fun w ↦ 𝓘(ℝ, (d.lieModels w).E))
      (InfiniteLocalPoints K H) d.compactSubgroup)
    (d.integralModel.restrictedProductContinuousMulEquiv Set.finite_empty)
    (fun w ↦ (d.compactSubgroup w).complexifiedSubtypeDifferential
      𝓘(ℝ, (d.lieModels w).F) 𝓘(ℝ, (d.lieModels w).E))

open Classical in
/-- At every finite place the local representation is smooth and admissible.
The finite adelic group supplies compact open subgroups in every open subgroup. -/
theorem AutomorphicRepresentation.isAdmissible_finite
    {d : AutomorphicData K H} (π : AutomorphicRepresentation.{u, a} d)
    (v : HeightOneSpectrum (𝓞 K)) : (π.finite v).IsAdmissible := by
  let _ := d.integralModel.finiteType
  exact π.isAdmissible_finite_of_isCoinitial
    NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup v

open Classical Representation in
/-- Almost everywhere the space fixed by the integral level is nonzero and finite-dimensional.
Admissibility gives finiteness since this level is compact open. The reference vector supplies
a nonzero element of that space away from finitely many places. -/
theorem AutomorphicRepresentation.eventually_finrank_invariants_pos
    {d : AutomorphicData K H} (π : AutomorphicRepresentation.{u, a} d) :
    ∀ᶠ v in cofinite, 0 <
      Module.finrank ℂ (invariants ((π.finite v).comp (d.integralModel.level v).subtype)) := by
  let _ := d.integralModel.finiteType
  filter_upwards [π.eventually_spherical] with v hv
  let U := d.integralModel.levelCompactOpenSubgroup v (by simp)
  have : Module.Finite ℂ (invariants ((π.finite v).comp (d.integralModel.level v).subtype)) := by
    rw [← d.integralModel.levelCompactOpenSubgroup_toSubgroup v (by simp)]
    exact (π.isAdmissible_finite v).finite_invariants U.toOpenSubgroup U.isCompact
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨π.ref v, fun g ↦ hv.2 g g.property⟩, ?_⟩
  exact fun he ↦ hv.1 (congrArg Subtype.val he)

end TauCeti.AdelicPoints
