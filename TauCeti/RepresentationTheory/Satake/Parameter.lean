/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Satake.Data
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Coinduced
public import TauCeti.RepresentationTheory.Hyperspecial
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Valuation
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Sqrt

/-!
# Normalized Satake parameters

For a Borel pair and compatible hyperspecial level, a point of the complex dual torus
determines a spherical Hecke character. The normalizing factor is the positive square
root of the absolute determinant of the adjoint action on the Lie algebra of the
kernel of the Borel projection. A uniformizer has valuation +1. We require the fixed space to be
nonzero and the character identity to hold on every fixed vector.
-/

public noncomputable section

open WithConv ValuativeRel Representation

namespace TauCeti.SatakeData

open LocalIntegration

open scoped PointTopology

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  (D : SatakeData H)

/-- The cocharacter lattice of the chosen Borel pair. -/
abbrev cocharacterLattice :=
  D.pair.torusObj.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice

/-- Complex points of the abstract dual torus. -/
abbrev dualTorus :=
  Multiplicative D.cocharacterLattice →* ℂˣ

/-- Valuation after projection from the Borel to the torus. -/
def valuation : D.pair.subgroup k →* Multiplicative D.cocharacterLattice :=
  D.unramified.valuationCocharacter.comp
    ((D.pair.torusProjection k D.projection).comp (D.pair.point k).toMulEquiv.toMonoidHom)

/-- Apply the canonical torus valuation to the projection of a Borel element. -/
theorem valuation_apply (b : D.pair.subgroup k) :
    D.valuation b = D.unramified.valuationCocharacter
      (D.pair.torusProjection k D.projection (D.pair.point k b)) :=
  (rfl)

/-- The cocharacters evaluated by an unramified Satake parameter are Galois fixed. -/
@[simp↓]
theorem smul_valuation (b : D.pair.subgroup k) (σ : Field.absoluteGaloisGroup k) :
    σ • (D.valuation b).toAdd = (D.valuation b).toAdd := by
  exact D.unramified.smul_valuationCocharacter
    (D.pair.torusProjection k D.projection (D.pair.point k b)) σ

/-- The positive square root of the modulus on the Borel. -/
def modulusSqrt : D.pair.subgroup k →* ℂˣ :=
  (adjointModulusSqrt k (CommHopfAlgCat.quotient H.obj D.pair.borel) k).toMonoidHom.comp
    (D.pair.point k).toMulEquiv.toMonoidHom

variable (b : D.pair.subgroup k) (hb : b.val ∈ D.model.integralPoints)

/-- Compute the normalizing character using the Borel's adjoint representation. -/
theorem modulusSqrt_apply :
    D.modulusSqrt b = adjointModulusSqrt k (CommHopfAlgCat.quotient H.obj D.pair.borel) k
      (D.pair.point k b) :=
  (rfl)

attribute [local instance] Derivation.adjointComodule in
/-- The determinant can equivalently be calculated on the kernel of the differential
of the Borel projection, the space occurring in normalized induction. -/
theorem coe_modulusSqrt_apply_ker :
    let φ := D.projection.section_.hom
    (D.modulusSqrt b : ℂ) = Real.sqrt ((normalizedAbsoluteValue k
      (LinearMap.det (M := ↥(φ.dualCotangentIntertwiner.ker.toSubmodule))
        (φ.dualCotangentIntertwiner.ker.toRepresentation (D.pair.point k b))) : ℚ≥0) : ℝ) := by
  have : Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H.obj D.pair.torus) :=
    TorusCommHopfAlgCat.instIsCocomm D.pair.torusObj
  exact coe_adjointModulusSqrt_apply_ker D.projection.section_.hom (D.pair.point k b)

include hb in
/-- The valuation is zero on the intersection of the Borel and level. -/
theorem valuation_eq_one : D.valuation b = 1 := by
  have hc : Continuous (D.pair.torusProjection k D.projection) :=
    BialgHom.continuous_mapDomain _
  have hu := D.isCompact_borelLevel.image hc
  rw [← Subgroup.coe_map] at hu
  refine D.unramified.valuationCocharacter_eq_one_of_isCompact hu
    ⟨D.pair.point k b, ?_, rfl⟩
  exact (D.point_mem_borelLevel_iff b).mpr hb

include hb in
/-- The modulus factor is trivial on the intersection of the Borel and level. -/
theorem modulusSqrt_eq_one : D.modulusSqrt b = 1 := by
  refine adjointModulusSqrt_eq_one_of_mem_of_isCompact D.isCompact_borelLevel
    (g := D.pair.point k b) ?_
  exact (D.point_mem_borelLevel_iff b).mpr hb

variable (t : D.dualTorus)

/-- The spherical Hecke character for normalized induction from the chosen dual torus point. -/
def heckeCharacter : D.model.integralPoints.HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ :=
  (ofLinearCharacter (D.modulusSqrt * t.comp D.valuation)).coindHeckeCharacter D.iwasawa
    (fun b hb ↦ by simp [D.modulusSqrt_eq_one b hb, D.valuation_eq_one b hb])

/-- The spherical character sees only the cocharacters in the image of the valuation. -/
theorem heckeCharacter_congr {s : D.dualTorus}
    (h : ∀ b, t (D.valuation b) = s (D.valuation b)) :
    D.heckeCharacter t = D.heckeCharacter s := by
  have ht : t.comp D.valuation = s.comp D.valuation := MonoidHom.ext h
  unfold heckeCharacter
  congr 2
  rw [ht]

variable {V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
  (π : Representation ℂ (WithConv (H →ₐ[k] k)) V)

/-- The normalized Satake relation for the given good data and dual torus point. -/
def IsSatakeParameter : Prop :=
  π.HasSphericalCharacter D.model.integralPoints (D.heckeCharacter t)

/-- To test a parameter, choose a family `γ` meeting every double coset and for each
`γ j` one finite coset system in the Borel. Only the indices `j` need to be tested. -/
theorem isSatakeParameter_iff_of_isCosetSystem
    {J : Type*} (γ : J → WithConv (H →ₐ[k] k))
    (hγ : ∀ g, ∃ j, g ∈ DoubleCoset.doubleCoset (γ j)
      D.model.integralPoints D.model.integralPoints)
    {ι : J → Type*} [∀ j, Fintype (ι j)]
    (b : ∀ j, ι j → D.pair.subgroup k)
    (hb : ∀ j, D.model.integralPoints.IsCosetSystem D.model.integralPoints (γ j)
      fun i ↦ (b j i).val) :
    D.IsSatakeParameter t π ↔
      Nontrivial (weightSpace (π.comp D.model.integralPoints.subtype) 1) ∧
        ∀ (j : J) (v : V), v ∈ weightSpace (π.comp D.model.integralPoints.subtype) 1 →
          ∑ i, π (b j i).val v =
            (∑ i, (D.modulusSqrt (b j i) : ℂ) * (t (D.valuation (b j i)) : ℂ)) • v := by
  rw [IsSatakeParameter, heckeCharacter,
    hasSphericalCharacter_coindHeckeCharacter_iff _ _ _ γ hγ b (fun _ _ ↦ 1) (by simpa using hb)]
  simp

/-- The double coset formula for the normalized Satake relation. It is independent of
the representatives and their factorizations into a Borel element and a level element. -/
theorem isSatakeParameter_iff :
    D.IsSatakeParameter t π ↔
      Nontrivial (weightSpace (π.comp D.model.integralPoints.subtype) 1) ∧
        ∀ (g : WithConv (H →ₐ[k] k)) (ι : Type u) [Fintype ι]
          (b : ι → D.pair.subgroup k) (a : ι → D.model.integralPoints),
          D.model.integralPoints.IsCosetSystem D.model.integralPoints g
            (fun i ↦ (b i).val * (a i).val) →
          ∀ v : V, v ∈ weightSpace (π.comp D.model.integralPoints.subtype) 1 →
            ∑ i, π ((b i).val * (a i).val) v =
              (∑ i, (D.modulusSqrt (b i) : ℂ) * (t (D.valuation (b i)) : ℂ)) • v := by
  constructor
  · intro h
    obtain ⟨hn, he⟩ := (hasSphericalCharacter_iff_doubleCosetOperator _ _ _).mp h
    refine ⟨hn, fun g ι _ b a hr v hv ↦ ?_⟩
    rw [← finsum_eq_sum_of_fintype, ← doubleCosetOperator_apply_eq_finsum_of_isCosetSystem hr hv,
      he g v hv, heckeCharacter,
      coindHeckeCharacter_indicatorDoubleCoset_eq_finsum _ _ _ b a hr]
    simp [finsum_eq_sum_of_fintype]
  · rintro ⟨hn, he⟩
    choose b hb using D.exists_borelCosetSystem
    let c (g : WithConv (H →ₐ[k] k)) := b g ∘ ULift.down.{u}
    have hc (g) := (hb g).comp_equiv Equiv.ulift.{u}
    rw [D.isSatakeParameter_iff_of_isCosetSystem t π id
      (fun g ↦ ⟨g, DoubleCoset.mem_doubleCoset_self _ _ g⟩) c hc]
    refine ⟨hn, fun g v hv ↦ ?_⟩
    simpa using he g _ (c g) (fun _ ↦ 1) (by simpa [c, Function.comp_def] using hc g) v hv

variable {D t π}

/-- Once a parameter is known, another point is a parameter precisely when the
two spherical characters agree. This does not presume the orbit classification. -/
theorem IsSatakeParameter.iff_heckeCharacter_eq (h : D.IsSatakeParameter t π)
    {s : D.dualTorus} :
    D.IsSatakeParameter s π ↔ D.heckeCharacter t = D.heckeCharacter s := by
  have := HasSphericalCharacter.nontrivial h
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  refine ⟨fun h' ↦ HasSphericalCharacter.unique h h', fun he ↦ ?_⟩
  rwa [IsSatakeParameter, ← he]

/-- A parameter witnesses a nonzero vector fixed by a hyperspecial subgroup. -/
theorem IsSatakeParameter.hasNonzeroHyperspecialFixedVector (h : D.IsSatakeParameter t π) :
    π.HasNonzeroHyperspecialFixedVector 𝒪[k] := by
  rw [IsSatakeParameter] at h
  exact (π.hasNonzeroHyperspecialFixedVector_iff_exists_nontrivial_weightSpace 𝒪[k]).mpr
    ⟨_, D.reductive.isHyperspecialSubgroup, h.nontrivial⟩

/-- Equivalent representations have the same normalized Satake parameters. -/
theorem IsSatakeParameter.map (h : D.IsSatakeParameter t π)
    {π' : Representation ℂ (WithConv (H →ₐ[k] k)) W} (e : π.Equiv π') :
    D.IsSatakeParameter t π' :=
  HasSphericalCharacter.map h e

end TauCeti.SatakeData
