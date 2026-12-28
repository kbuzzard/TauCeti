/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Irreducible.Admissible
public import TauCeti.RepresentationTheory.Automorphic.Factors
public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct

/-!
# Automorphic representations with a factor at each place

For each infinite place give an irreducible compatible Harish-Chandra module.
For each finite place give an action on a vector space and a reference vector.
We test occurrence on the tensor product of precisely these modules. In
particular the local factors used in subsequent comparisons are part of
the representation. This does not require a factorization theorem.

The arithmetic case uses the product identifications for the group
at finite places and for the compact group and Lie algebra at infinity.
The latter identify the group action with the product of the local actions
and the Lie action with the sum of the local actions.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Manifold TensorProduct RestrictedProduct

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ}
  {ι : Type*} [DecidableEq ι] {F : ι → Type*} [∀ i, Group (F i)] {J : ∀ i, Subgroup (F i)}
  [∀ i, TopologicalSpace (F i)]
  {S : Type*} [Fintype S] [DecidableEq S]
  {L : S → Type*} [∀ v, LieRing (L v)] [∀ v, LieAlgebra ℂ (L v)]
  [∀ v, Module ℝ (L v)]
  {E' H' : S → Type*} [∀ v, NormedAddCommGroup (E' v)] [∀ v, NormedSpace ℝ (E' v)]
  [∀ v, TopologicalSpace (H' v)] {I' : ∀ v, ModelWithCorners ℝ (E' v) (H' v)}
  {C : S → Type*} [∀ v, TopologicalSpace (C v)]
  [∀ v, ChartedSpace (H' v) (C v)] [∀ v, Group (C v)]
  {α : ∀ v, Representation ℂ (C v) (L v)} [∀ v, (α v).IsLieAction]

/-- An automorphic representation given with its local factors and a proof
that their tensor occurs in automorphic forms. Occurrence forces local
irreducibility. Admissibility at finite places follows when every open
subgroup of the finite part contains a compact open subgroup. -/
structure FactoredRepresentation (Γ : Subgroup (G × D)) (height : G × D → ℝ)
    (e : GKModule.ProductHom ((Lie.complexAd I G).comp K.subtype) α)
    (p : D ≃ₜ* Πʳ i, [F i, J i]) (δ : ∀ v, GroupLieAlgebra (I' v) (C v) →ₗ[ℝ] L v) where
  /-- A Harish-Chandra module for each infinite place. -/
  infinity : ∀ v, TauCeti.GKModule.IrreducibleAdmissible.{u} (α v) (δ v)
  /-- The vector spaces of the finite factors. -/
  W : ι → Type w
  [add : ∀ i, AddCommGroup (W i)]
  [module : ∀ i, Module ℂ (W i)]
  /-- The actions of the groups at the finite places. -/
  finite : ∀ i, Representation ℂ (F i) (W i)
  /-- Reference vectors for the restricted tensor product. -/
  ref : ∀ i, W i
  /-- Almost everywhere spherical references and occurrence of the full tensor. -/
  occurs :
    letI := e.lieRingModule (fun v ↦ (infinity v).V)
    letI := e.lieModule (fun v ↦ (infinity v).V)
    IsAutomorphicTensor Γ height p (e.tensor (fun v ↦ (infinity v).rep)) finite ref

attribute [instance] FactoredRepresentation.add FactoredRepresentation.module

namespace FactoredRepresentation

variable {e : GKModule.ProductHom ((Lie.complexAd I G).comp K.subtype) α}
  {p : D ≃ₜ* Πʳ i, [F i, J i]} {δ : ∀ v, GroupLieAlgebra (I' v) (C v) →ₗ[ℝ] L v}
  (π : FactoredRepresentation Γ height e p δ)

/-- At each finite place the representation is irreducible. -/
theorem isIrreducible_finite (i : ι) : (π.finite i).IsIrreducible :=
  letI := e.lieRingModule (fun v ↦ (π.infinity v).V)
  letI := e.lieModule (fun v ↦ (π.infinity v).V)
  π.occurs.isIrreducible_factor i

/-- If every open subgroup of the finite part contains a compact open subgroup,
the representations at the finite places are smooth and admissible. -/
theorem isAdmissible_finite_of_isCoinitial
    (hD : IsCoinitial {U : OpenSubgroup D | IsCompact (U : Set D)}) (i : ι) :
    (π.finite i).IsAdmissible :=
  letI := e.lieRingModule (fun v ↦ (π.infinity v).V)
  letI := e.lieModule (fun v ↦ (π.infinity v).V)
  π.occurs.isAdmissible_factor hD i

/-- Almost all reference vectors are nonzero and fixed by the chosen local subgroup. -/
theorem eventually_spherical :
    ∀ᶠ i in cofinite, π.ref i ≠ 0 ∧ ∀ g ∈ J i, π.finite i g (π.ref i) = π.ref i :=
  letI := e.lieRingModule (fun v ↦ (π.infinity v).V)
  letI := e.lieModule (fun v ↦ (π.infinity v).V)
  π.occurs.eventually_ref_ne_zero.and π.occurs.eventually_fixed

/-- Forget the presentation, retaining the three commuting actions on the tensor. -/
def joint :
    letI := e.lieRingModule (fun v ↦ (π.infinity v).V)
    letI := e.lieModule (fun v ↦ (π.infinity v).V)
    GKModule.CommutingAction ((e.tensor (fun v ↦ (π.infinity v).rep)).tensor
      (GKModule.trivial ((Lie.complexAd I G).comp K.subtype) (RestrictedTensor ℂ π.W π.ref))) D :=
  letI := e.lieRingModule (fun v ↦ (π.infinity v).V)
  letI := e.lieModule (fun v ↦ (π.infinity v).V)
  (e.tensor (fun v ↦ (π.infinity v).rep)).externalTensor
    ((Representation.restrictedTensor π.finite π.ref π.occurs.eventually_fixed).comp p.toMonoidHom)

/-- The simultaneous action is an irreducible admissible subquotient of forms. -/
theorem isAutomorphicRepresentation :
    letI := e.lieRingModule (fun v ↦ (π.infinity v).V)
    letI := e.lieModule (fun v ↦ (π.infinity v).V)
    IsAutomorphicRepresentation I Γ K height π.joint := by
  let := e.lieRingModule (fun v ↦ (π.infinity v).V)
  let := e.lieModule (fun v ↦ (π.infinity v).V)
  exact π.occurs.occurs

/-- Change all local models by specified isomorphisms, allowing the finite
reference lines to be rescaled away from finitely many places. The new
factors are again required to be compatible Harish-Chandra modules.
The new carrier family reduces to `W'` so that the finite actions and
reference vectors have their prescribed dependent types. -/
@[simps infinity W finite ref]
abbrev changeFactors (r : ∀ v, TauCeti.GKModule.IrreducibleAdmissible (α v) (δ v))
    (q : ∀ v, (π.infinity v).rep.Hom (r v).rep) (hq : ∀ v, Function.Bijective (q v))
    {W' : ι → Type*} [∀ i, AddCommGroup (W' i)] [∀ i, Module ℂ (W' i)]
    {τ : ∀ i, Representation ℂ (F i) (W' i)} {w' : ∀ i, W' i}
    (f : ∀ i, (π.finite i).Equiv (τ i))
    (c : ι → ℂˣ) (hc : ∀ᶠ i in cofinite, (c i : ℂ) • f i (π.ref i) = w' i) :
    FactoredRepresentation Γ height e p δ where
  infinity := r
  W := W'
  finite := τ
  ref := w'
  occurs := by
    let := e.lieRingModule (fun v ↦ (π.infinity v).V)
    let := e.lieModule (fun v ↦ (π.infinity v).V)
    let := e.lieRingModule (fun v ↦ (r v).V)
    let := e.lieModule (fun v ↦ (r v).V)
    exact π.occurs.of_equiv (e.tensorHom q) (e.tensorHom_bijective hq) f c hc

end FactoredRepresentation

end TauCeti.adelicSmoothFunctions
