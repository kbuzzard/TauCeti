/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.InfinitesimalWeight
public import TauCeti.NumberTheory.NumberField.InfinitePlace.MaximalTorus.Transport
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# The geometric tori belonging to a fixed Cartan subalgebra

The tangent comparison at each embedding determines the corresponding
connected subgroup over the complex numbers. A change of coordinates on
that torus transports its integral weights and their differentials.
-/

public section

open NumberField LieAlgebra
open scoped TensorProduct

namespace TauCeti.AdelicPoints.WeightCoordinates

open PointTopology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {K H : Type} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H] {d : AutomorphicData K H} {w : InfinitePlace K}
  (c c' : WeightCoordinates d w)

local notation "L" => d.LocalLie w
local notation "Z" => center ℂ L

/-- The tangent image of a geometric torus is determined by the Cartan subalgebra. -/
theorem mem_lieSubalgebra_iff (σ : w.EmbeddingAt) (x : GeometricTangent H σ) :
    letI := σ.val.toAlgebra
    x ∈ (c.tori.torus σ).definingIdeal.lieSubalgebra (B := ℂ) ↔
      ∃ (z : Z) (y : c.cartan), d.tangentAtEmbedding σ (z.val + y.val.val) = x := by
  let := σ.val.toAlgebra
  rw [SplitMaximalTorus.lieSubalgebra_definingIdeal, LieHom.mem_range]
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨⟨z, y⟩, h⟩ := c.tangent.surjective (fun _ ↦ X)
    refine ⟨z, y, ?_⟩
    rw [← c.commutes, h, ArchimedeanTori.tangentInclusion_apply]
  · rintro ⟨z, y, rfl⟩
    refine ⟨c.tangent (z, y) σ, ?_⟩
    rw [← c.tori.tangentInclusion_apply, c.commutes]

/-- Two presentations of the same Cartan give the same geometric torus at each label. -/
theorem definingIdeal_eq (h : c.cartan = c'.cartan) (σ : w.EmbeddingAt) :
    letI := σ.val.toAlgebra
    (c.tori.torus σ).definingIdeal = (c'.tori.torus σ).definingIdeal := by
  let := σ.val.toAlgebra
  apply HopfIdeal.eq_of_lieSubalgebra_eq_of_geometricallyConnected
    (torusCommHopfAlgProperty.geometricallyConnected ℂ _
      (splitTorusCommHopfAlgProperty.torus ℂ _ (c.tori.torus σ).splitTorus_quotient))
    (torusCommHopfAlgProperty.geometricallyConnected ℂ _
      (splitTorusCommHopfAlgProperty.torus ℂ _ (c'.tori.torus σ).splitTorus_quotient))
  ext x
  rw [c.mem_lieSubalgebra_iff, c'.mem_lieSubalgebra_iff, h]

/-- The original embedding forces compatible integral coordinates on the two tori. -/
theorem nonempty_reparametrization (h : c.cartan = c'.cartan) :
    Nonempty (c.tori.Reparametrization c'.tori) :=
  (c.tori.nonempty_reparametrization_iff c'.tori).mpr (c.definingIdeal_eq c' h)

variable {c c'} (e : c.tori.Reparametrization c'.tori)

/-- Reparametrization preserves the infinitesimal functional on the common subalgebra. -/
theorem latticeMap_apply_eq (m : c.tori.Weight) (z : Z) (x : c.cartan) (y : c'.cartan)
    (h : x.val = y.val) :
    (c.latticeMap m).1 z + (c.latticeMap m).2 x =
      (c'.latticeMap (e.weights m)).1 z + (c'.latticeMap (e.weights m)).2 y := by
  rw [latticeMap_apply, latticeMap_apply]
  apply e.differential_eq
  intro σ
  rw [c.commutes, c'.commutes, h]

/-- Changing coordinates preserves the differential on the centre. -/
theorem fst_latticeMap_eq (m : c.tori.Weight) :
    (c.latticeMap m).1 = (c'.latticeMap (e.weights m)).1 := by
  ext z
  simpa only [map_zero, add_zero] using latticeMap_apply_eq e m z 0 0 rfl

/-- Changing coordinates preserves the differential on the intersection of the two Cartans. -/
theorem snd_latticeMap_apply_eq (m : c.tori.Weight) (x : c.cartan) (y : c'.cartan)
    (hxy : x.val = y.val) : (c.latticeMap m).2 x = (c'.latticeMap (e.weights m)).2 y := by
  simpa only [map_zero, zero_add] using latticeMap_apply_eq e m 0 x y hxy

/-- Reparametrizing the same geometric tori over a fixed Cartan preserves equality
of the labelled classes, even for characters that have not arisen from a module. -/
theorem weightClass_eq_iff_of_cartan_eq (h : c.cartan = c'.cartan) (m n : c.tori.Weight) :
    c.weightClass m = c.weightClass n ↔
      c'.weightClass (e.weights m) = c'.weightClass (e.weights n) := by
  have h₁ := fst_latticeMap_eq e
  have h₂ := snd_latticeMap_apply_eq e
  cases c
  cases c'
  cases h
  rw [weightClass_eq_iff, weightClass_eq_iff, h₁ m, h₁ n,
    LinearMap.ext fun x ↦ h₂ m x x rfl, LinearMap.ext fun x ↦ h₂ n x x rfl]

variable (M : Type*) [AddCommGroup M] [Module ℂ M]
  [LieRingModule (d.LocalLie w) M] [LieModule ℂ (d.LocalLie w) M]

/-- For a fixed Cartan, changing the tori and their parametrizations preserves
the integral infinitesimal weight at every embedding. -/
theorem hasWeight_iff_of_cartan_eq (h : c.cartan = c'.cartan) (m : c.tori.Weight) :
    c.HasWeight M m ↔ c'.HasWeight M (e.weights m) := by
  have h₁ := fst_latticeMap_eq e
  have h₂ := snd_latticeMap_apply_eq e
  cases c
  cases c'
  cases h
  rw [hasWeight_iff, hasWeight_iff]
  rw [h₁ m, LinearMap.ext fun x ↦ h₂ m x x rfl]

/-- Testing existence of an integral weight for a specified Cartan does not depend
on how one identifies its geometric tori. -/
theorem exists_hasWeight_iff_of_cartan_eq (h : c.cartan = c'.cartan) :
    (∃ m, c.HasWeight M m) ↔ ∃ m, c'.HasWeight M m := by
  obtain ⟨f⟩ := c.nonempty_reparametrization c' h
  exact f.weights.toEquiv.exists_congr fun m ↦ hasWeight_iff_of_cartan_eq f M h m

end TauCeti.AdelicPoints.WeightCoordinates
