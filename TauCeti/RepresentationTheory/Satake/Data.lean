/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Pair
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Hecke
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Basic
public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Data for the unramified Satake test

A rational Borel pair, with torus split over a finite unramified extension, specifies
the quasi-split group and torus used for normalized induction. A reductive integral
model supplies the hyperspecial subgroup. Compatibility means the group of local
points is the product of the Borel and the hyperspecial subgroup. Thus every double
coset has a finite system of representatives in the Borel.
-/

public noncomputable section

open ValuativeRel WithConv

namespace TauCeti

open IntegralModel TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

namespace BorelPair

variable (P : BorelPair H) (A : Type*) [CommRing A] [Algebra k A]

/-- The Borel as a subgroup of the ambient group of points. -/
abbrev subgroup : Subgroup (WithConv (H →ₐ[k] A)) :=
  quotientPointsSubgroup H.obj P.borel (CommAlgCat.of k A)

variable [TopologicalSpace A]

open scoped PointTopology

/-- Read a member of the Borel subgroup as a point of its own coordinate ring, with
the same topology in the subgroup and in the intrinsic coordinates. -/
abbrev point :
    P.subgroup A ≃ₜ* WithConv (CommHopfAlgCat.quotient H.obj P.borel →ₐ[k] A) :=
  (PointTopology.quotientPointsSubgroupContinuousMulEquiv A H.obj P.borel).symm

/-- The intrinsic Borel point has the given ambient point as its image. -/
theorem quotientPointsHom_point (b : P.subgroup A) :
    quotientPointsHom H.obj P.borel (CommAlgCat.of k A) (P.point A b) = b.val := by
  rw [← PointTopology.coe_quotientPointsSubgroupContinuousMulEquiv_apply]
  exact congrArg Subtype.val ((P.point A).symm_apply_apply b)

end BorelPair

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- A choice of good data for the Satake relation at one place. -/
structure SatakeData (H : FiniteTypeCommHopfAlgCat.{u, u} k) where
  /-- A rational Borel and a maximal torus in it. -/
  pair : BorelPair H
  /-- The projection to the torus. -/
  projection : pair.TorusProjection
  /-- The torus splits over a finite unramified extension. -/
  unramified : pair.torusObj.IsUnramified
  /-- An integral model defining the level. -/
  model : SmoothModel 𝒪[k] k H
  /-- Reductivity makes the subgroup hyperspecial. -/
  reductive : model.IsReductive
  /-- The Iwasawa decomposition for this Borel and level. -/
  iwasawa : ∀ g : WithConv (H →ₐ[k] k),
    ∃ b ∈ pair.subgroup k, ∃ x ∈ model.integralPoints, g = b * x

namespace SatakeData

open scoped PointTopology Pointwise

variable (D : SatakeData H)

/-- The double coset of `g` has a finite system of representatives in the Borel,
one for each left coset of the hyperspecial level. -/
theorem exists_borelCosetSystem (g : WithConv (H →ₐ[k] k)) :
    ∃ b : Fin ((ConjAct.toConjAct g • D.model.integralPoints).relIndex D.model.integralPoints) →
        D.pair.subgroup k,
      D.model.integralPoints.IsCosetSystem D.model.integralPoints g fun i ↦ (b i).val := by
  refine (D.model.integralPoints.exists_isCosetSystem_fin_subtype_iff D.model.integralPoints
    g (D.pair.subgroup k : Set _)).mpr ⟨inferInstance, ?_⟩
  intro x _
  obtain ⟨b, hb, a, ha, eq⟩ := D.iwasawa x
  exact ⟨b, hb, a, ha, eq.symm⟩

/-- The part of the level lying in the Borel, as a subgroup of the Borel's own points. -/
def borelLevel : Subgroup (WithConv (CommHopfAlgCat.quotient H.obj D.pair.borel →ₐ[k] k)) :=
  D.model.integralPoints.comap (quotientPointsHom H.obj D.pair.borel (CommAlgCat.of k k)).hom

/-- For a Borel element, membership in this subgroup can be tested in the ambient group. -/
theorem point_mem_borelLevel_iff (b : D.pair.subgroup k) :
    D.pair.point k b ∈ D.borelLevel ↔ b.val ∈ D.model.integralPoints := by
  change quotientPointsHom H.obj D.pair.borel (CommAlgCat.of k k)
    (D.pair.point k b) ∈ D.model.integralPoints ↔ _
  rw [BorelPair.quotientPointsHom_point]

/-- The intersection of the Borel with the level is compact in the Borel's own topology. -/
theorem isCompact_borelLevel :
    IsCompact (D.borelLevel : Set (WithConv (H.obj.quotient D.pair.borel →ₐ[k] k))) := by
  have h : Topology.IsClosedEmbedding
      (quotientPointsHom H.obj D.pair.borel (CommAlgCat.of k k)) := by
    rw [coe_quotientPointsHom]
    exact BialgHom.isClosedEmbedding_mapDomain_of_surjective
      (_root_.CommHopfAlgCat.mkQuotient_surjective H.obj D.pair.borel)
  exact h.isProperMap.isCompact_preimage D.model.isCompact_integralPoints

end SatakeData

end TauCeti
