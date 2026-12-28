/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.ExternalTensor.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Admissibility of the factors of a joint action

Fixing a nonzero vector at a finite level embeds the archimedean module
in the joint module at that level. Conversely, fixing an irreducible
compact type at infinity embeds each space of finite level vectors
in the corresponding multiplicity space.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.GKModule

variable {k L K D V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  {M : GKModule Ad V} {U : Type*} [AddCommGroup U] [Module k U]
  [Group D] {σ : Representation k D U}

local notation "T" => TrivialLieModule k L U

variable (M σ) in
/-- A vector fixed by a finite level gives a `K`-intertwiner into the joint
module at that level by tensoring on the right with that vector. -/
def tensorFixed (J : Subgroup D) :
    Representation.invariants (σ.comp J.subtype) →ₗ[k]
      M.ρ.IntertwiningMap ((M.tensor (GKModule.trivial Ad U)).submodule
        ((M.externalTensor σ).invariants J)).ρ where
  toFun u :=
    { toLinearMap := LinearMap.codRestrict _
        ((TensorProduct.mk k V T).flip (show T from u.val)) (fun v ↦ by
          apply (M.externalTensor σ).mem_invariants.mpr
          intro g
          change (M.externalTensor σ).ρ g.val (v ⊗ₜ[k] (show T from u.val)) = _
          rw [externalTensor_ρ_apply_tmul]
          have h : σ g.val u.val = u.val := u.property g
          rw [h]
          rfl)
      isIntertwining' g := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        rw [LinearMap.comp_apply, LinearMap.comp_apply, submodule_ρ_apply_coe]
        have h := tensor_ρ_apply_tmul M (GKModule.trivial Ad U) g v (show T from u.val)
        rw [trivial_ρ_apply] at h
        exact h.symm }
  map_add' u u' := by
    ext v
    exact TensorProduct.tmul_add ..
  map_smul' c u := by
    ext v
    exact map_smul (TensorProduct.mk k V T v) c (show T from u.val)

@[simp]
theorem tensorFixed_apply_coe {J : Subgroup D}
    (u : Representation.invariants (σ.comp J.subtype)) (v : V) :
    (M.tensorFixed σ J u v).val = v ⊗ₜ[k] (show T from u.val) := by
  rfl

theorem tensorFixed_injective {J : Subgroup D}
    {u : Representation.invariants (σ.comp J.subtype)} (hu : u ≠ 0) :
    Function.Injective (M.tensorFixed σ J u) := by
  apply (injective_iff_map_eq_zero (M.tensorFixed σ J u).toLinearMap).2
  intro v hv
  have h : (M.tensorFixed σ J u v).val = 0 := congrArg Subtype.val hv
  rw [tensorFixed_apply_coe] at h
  exact by_contra fun hn ↦ tmul_ne_zero (N := T) hn (fun e ↦ hu (Subtype.ext e)) h

variable [TopologicalSpace D]

/-- Smoothness can be read on the second factor if the first factor is nonzero. -/
theorem isSmooth_right_of_externalTensor [Nontrivial V] [(M.externalTensor σ).ρ.IsSmooth] :
    σ.IsSmooth := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : σ.IntertwiningMap (M.externalTensor σ).ρ :=
    { toLinearMap := (show U →ₗ[k] V ⊗[k] T from TensorProduct.mk k V T v)
      isIntertwining' g := LinearMap.ext fun u ↦ (externalTensor_ρ_apply_tmul M σ g v u).symm }
  apply Representation.IsSmooth.of_injective f
  apply (injective_iff_map_eq_zero f.toLinearMap).2
  intro u hu
  exact by_contra fun hn ↦ tmul_ne_zero (N := T) hv hn hu

/-- Joint admissibility implies admissibility of the second factor as a smooth
representation, provided the first factor is nonzero. -/
theorem isAdmissible_right_of_externalTensor [Nontrivial V]
    (ha : (M.externalTensor σ).IsAdmissible) : σ.IsAdmissible := by
  have := ha.isSmooth
  refine Representation.isAdmissible_iff.mpr
    ⟨isSmooth_right_of_externalTensor (M := M), fun J hJ ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨P, _, hP⟩ :=
    Representation.exists_isIrreducible_subrepresentation_of_isGFinite (M.isGFinite v) hv
  have := hP.nontrivial
  have := (ha.hasFiniteMultiplicities_invariants J hJ).finiteDimensional P.toRepresentation
  let R := ((M.tensor (GKModule.trivial Ad U)).submodule
    ((M.externalTensor σ).invariants J.toSubgroup)).ρ
  let F := ((Representation.IntertwiningMap.llcomp P.toRepresentation M.ρ R).flip
    P.subtype).comp (M.tensorFixed σ J.toSubgroup)
  apply Module.Finite.of_injective F
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨x, hx⟩ := exists_ne (0 : P.toSubmodule)
  have hxu : M.tensorFixed σ J.toSubgroup u (P.subtype x) = 0 :=
    DFunLike.congr_fun hu x
  by_contra hn
  apply hx
  have hzero := tensorFixed_injective hn (hxu.trans (map_zero _).symm)
  exact P.subtype_injective (hzero.trans (map_zero _).symm)

/-- For an irreducible admissible external tensor product, the first factor
is a Harish-Chandra module if every open subgroup of the second group
contains a compact open subgroup. -/
theorem isHarishChandraModule_of_externalTensor
    (hD : IsCoinitial {J : OpenSubgroup D | IsCompact (J : Set D)})
    (hi : (M.externalTensor σ).IsIrreducible)
    (ha : (M.externalTensor σ).IsAdmissible) : M.IsHarishChandraModule := by
  have hl := isIrreducible_left_of_externalTensor hi
  have := hl.nontrivial
  have := (isIrreducible_right_of_externalTensor hi).nontrivial
  have := ha.isSmooth
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hs := isSmooth_right_of_externalTensor (M := M) (σ := σ)
  obtain ⟨J, hJ, hJu⟩ := hD ⟨σ.stabilizer u, hs.isOpen_stabilizer u⟩
  let w : Representation.invariants (σ.comp J.toSubgroup.subtype) :=
    ⟨u, fun g ↦ Representation.mem_stabilizer.mp (hJu g.property)⟩
  have hw : w ≠ 0 := fun e ↦ hu (congrArg Subtype.val e)
  exact hl.isHarishChandraModule_iff.mpr ((ha.hasFiniteMultiplicities_invariants J hJ).of_injective
    (M.tensorFixed σ J.toSubgroup w) (tensorFixed_injective hw))

end TauCeti.GKModule
