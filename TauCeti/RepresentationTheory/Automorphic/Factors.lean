/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Compatible
public import TauCeti.RepresentationTheory.GKModule.Compatible.TensorTrivial
public import TauCeti.RepresentationTheory.GKModule.ExternalTensor.Admissible
public import TauCeti.RepresentationTheory.Tensor.Restricted.IrreducibleFactors
public import TauCeti.RepresentationTheory.Tensor.Restricted.Local

/-!
# Occurrence with specified local factors

We fix the module at infinity and the local representations at the finite places.
Their algebraic tensor product, restricted with respect to vectors fixed almost
everywhere, has all three actions needed in the automorphic occurrence test.

The subgroups at finite places and the identification with their restricted
product are inputs. The factor at infinity is the joint archimedean
module. Irreducibility follows from the occurrence condition, as does compatibility
at infinity for a smooth inclusion. Local admissibility follows when each open
subgroup of the finite part contains a compact open subgroup.
Splitting the archimedean module over the infinite places is a separate operation.
-/

public section

open Filter
open scoped ContDiff Manifold TensorProduct RestrictedProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}
  {ι : Type*} [DecidableEq ι] {F : ι → Type*} [∀ i, Group (F i)] {J : ∀ i, Subgroup (F i)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {M : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
    ((Lie.complexAd I G).comp K.subtype) V}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {σ : ∀ i, Representation ℂ (F i) (W i)} {w : ∀ i, W i}

/-- Changing both the model at infinity and the models at the finite places preserves
automorphic occurrence. The isomorphisms carry the chosen reference lines to one another
away from a finite set, with specified scalars. -/
theorem isAutomorphicRepresentation_restrictedTensor_iff_of_equiv
    {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V']
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V']
    {N : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
      ((Lie.complexAd I G).comp K.subtype) V'}
    {W' : ι → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module ℂ (W' i)]
    {τ : ∀ i, Representation ℂ (F i) (W' i)} {w' : ∀ i, W' i}
    (p : D →* Πʳ i, [F i, J i])
    (hw : ∀ᶠ i in cofinite, ∀ g ∈ J i, σ i g (w i) = w i)
    (q : M.Hom N) (hq : Function.Bijective q) (e : ∀ i, (σ i).Equiv (τ i))
    (c : ι → ℂˣ) (hc : ∀ᶠ i in cofinite, (c i : ℂ) • e i (w i) = w' i) :
    let hw' := Representation.IntertwiningMap.eventually_fixed hw (w' := w')
      (fun i ↦ (c i : ℂ) • (e i).toIntertwiningMap) hc
    IsAutomorphicRepresentation I Γ K height
        (M.externalTensor ((Representation.restrictedTensor σ w hw).comp p)) ↔
      IsAutomorphicRepresentation I Γ K height
        (N.externalTensor ((Representation.restrictedTensor τ w' hw').comp p)) := by
  intro hw'
  rw [isAutomorphicRepresentation_iff, isAutomorphicRepresentation_iff]
  exact exists_congr fun A ↦
    GKModule.externalTensor_isIrreducibleAdmissibleSubquotientOf_iff A.joint q hq
      ((Representation.Equiv.restrictedTensor hw hw' (fun i ↦ (e i).smulOfUnit (c i))
        (eventually_cofinite.mp (by
          simpa only [Representation.Equiv.smulOfUnit_apply] using hc))).res p)

variable [∀ i, TopologicalSpace (F i)]

/-- The algebraic and smooth conditions on a family of representations whose
tensor product is automorphic. The arithmetic application supplies the groups,
the compact open subgroups `J` and the joint archimedean module. -/
structure IsAutomorphicTensor (Γ : Subgroup (G × D)) (height : G × D → ℝ)
    (p : D ≃ₜ* Πʳ i, [F i, J i])
    (M : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
      ((Lie.complexAd I G).comp K.subtype) V)
    (σ : ∀ i, Representation ℂ (F i) (W i)) (w : ∀ i, W i) : Prop where
  /-- The chosen subgroups fix the references at almost every place. -/
  eventually_fixed : ∀ᶠ i in cofinite, ∀ g ∈ J i, σ i g (w i) = w i
  /-- Occurrence of this very tensor product with its natural joint action. -/
  occurs : IsAutomorphicRepresentation I Γ K height
    (M.externalTensor ((Representation.restrictedTensor σ w eventually_fixed).comp p.toMonoidHom))

namespace IsAutomorphicTensor

variable {p : D ≃ₜ* Πʳ i, [F i, J i]}

/-- The factor at infinity is irreducible because the full tensor is. -/
theorem isIrreducible (h : IsAutomorphicTensor Γ height p M σ w) : M.IsIrreducible :=
  GKModule.isIrreducible_left_of_externalTensor h.occurs.isIrreducible

/-- The joint occurrence condition implies the Harish-Chandra condition at infinity. -/
theorem isHarishChandraModule (h : IsAutomorphicTensor Γ height p M σ w)
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)}) :
    M.IsHarishChandraModule :=
  GKModule.isHarishChandraModule_of_externalTensor hD h.occurs.isIrreducible
    h.occurs.isAdmissible

/-- The restricted tensor of the finite local representations is irreducible. -/
theorem isIrreducible_restrictedTensor (h : IsAutomorphicTensor Γ height p M σ w) :
    Representation.IsIrreducible
      ((Representation.restrictedTensor σ w h.eventually_fixed).comp p.toMonoidHom) :=
  GKModule.isIrreducible_right_of_externalTensor h.occurs.isIrreducible

/-- Admissibility of the finite action follows directly from joint admissibility,
without separate assumptions on the dimensions of the spherical spaces. -/
theorem isAdmissible_restrictedTensor (h : IsAutomorphicTensor Γ height p M σ w) :
    Representation.IsAdmissible
      ((Representation.restrictedTensor σ w h.eventually_fixed).comp p.toMonoidHom) := by
  have := h.isIrreducible.nontrivial
  exact GKModule.isAdmissible_right_of_externalTensor h.occurs.isAdmissible

/-- Zero reference vectors can only occur at finitely many exceptional places. -/
theorem eventually_ref_ne_zero (h : IsAutomorphicTensor Γ height p M σ w) :
    ∀ᶠ i in cofinite, w i ≠ 0 := by
  have := h.isIrreducible_restrictedTensor.nontrivial
  exact RestrictedTensor.eventually_ref_ne_zero ℂ

/-- Each local representation at a finite place is irreducible. -/
theorem isIrreducible_factor (h : IsAutomorphicTensor Γ height p M σ w) (i : ι) :
    (σ i).IsIrreducible := by
  have := h.isIrreducible_restrictedTensor
  exact (Representation.IsIrreducible.of_comp
    (ρ := Representation.restrictedTensor σ w h.eventually_fixed)
    p.toMonoidHom).of_restrictedTensor i

/-- Each finite local representation is smooth and admissible. -/
theorem isAdmissible_factor (h : IsAutomorphicTensor Γ height p M σ w)
    (hD : IsCoinitial {B : OpenSubgroup D | IsCompact (B : Set D)}) (i : ι) :
    (σ i).IsAdmissible := by
  have := h.isIrreducible_restrictedTensor.nontrivial
  have := h.isAdmissible_restrictedTensor
  exact Representation.IsAdmissible.of_restrictedTensor_comp (hw := h.eventually_fixed)
    (p := p.toMonoidHom) p.toHomeomorph.isQuotientMap.isCoinducing hD i

/-- Occurrence forces the factor at infinity to be compatible with the
differential of the chosen compact subgroup inclusion. -/
theorem isCompatible (h : IsAutomorphicTensor Γ height p M σ w)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' K]
    (hK : ContMDiff I' I ∞ (K.subtype : K → G)) :
    M.IsCompatible (compactDifferential I K I') := by
  have := h.isIrreducible_restrictedTensor.nontrivial
  exact GKModule.isCompatible_tensorTrivial_iff.mp (h.occurs.isCompatible hK)

/-- Local equivalences may carry the reference lines to one another with
different scalars at each place. The exceptional set can also be changed. -/
theorem of_equiv (h : IsAutomorphicTensor Γ height p M σ w)
    {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V']
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V']
    {N : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
      ((Lie.complexAd I G).comp K.subtype) V'}
    (q : M.Hom N) (hq : Function.Bijective q)
    {W' : ι → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module ℂ (W' i)]
    {τ : ∀ i, Representation ℂ (F i) (W' i)} {w' : ∀ i, W' i}
    (e : ∀ i, (σ i).Equiv (τ i))
    (c : ι → ℂˣ) (hc : ∀ᶠ i in cofinite, (c i : ℂ) • e i (w i) = w' i) :
    IsAutomorphicTensor Γ height p N τ w' := by
  exact ⟨Representation.IntertwiningMap.eventually_fixed h.eventually_fixed
      (fun i ↦ (c i : ℂ) • (e i).toIntertwiningMap) hc,
    (isAutomorphicRepresentation_restrictedTensor_iff_of_equiv p.toMonoidHom
      h.eventually_fixed q hq e c hc).mp h.occurs⟩

end IsAutomorphicTensor

end TauCeti.adelicSmoothFunctions
