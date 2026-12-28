/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.ExternalTensor
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Irreducibility of the two factors

If the joint representation on a tensor product is irreducible, then
both factors are irreducible. Tensoring a quotient map with the identity
exhibits a proper nonzero submodule of either factor as an obstruction to
joint irreducibility.
-/

public section

open scoped TensorProduct

namespace TauCeti.GKModule

variable {k L K D V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Monoid K]
  {Ad : Representation k K L} [Representation.IsLieAction Ad]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  {M : GKModule Ad V} {U : Type*} [AddCommGroup U] [Module k U]
  [Monoid D] {σ : Representation k D U}

local notation "T" => TrivialLieModule k L U

-- With either pure tensor inclusion as i, the kernel of a joint quotient map
-- pulls back to the given submodule P. If P is nonzero, the kernel is everything.
private theorem mem_of_quotient
    {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
    {N : GKModule Ad W} {A : M.CommutingAction D} {B : N.CommutingAction D} {q : M.Hom N}
    (h : A.IsIrreducible) (hq : A.ρ.IsIntertwiningMap B.ρ q.toLieModuleHom.toLinearMap)
    {P : Submodule k U} (hp : P ≠ ⊥) (i : U → V) (hi : ∀ x, x ≠ 0 → i x ≠ 0)
    (hP : ∀ x, q (i x) = 0 ↔ x ∈ P) (x : U) : x ∈ P := by
  have hs : A.IsStable ((⊥ : GKSubmodule N).comap q) := by
    apply hq.isStable_comap
    rw [CommutingAction.isStable_iff]
    simp
  have mem (y : U) : i y ∈ (⊥ : GKSubmodule N).comap q ↔ y ∈ P := by
    rw [GKSubmodule.mem_comap, GKSubmodule.mem_bot, hP]
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have hn : (⊥ : GKSubmodule N).comap q ≠ ⊥ := by
    intro he
    have hm := (mem y).mpr hy
    rw [he, GKSubmodule.mem_bot] at hm
    exact hi y hne hm
  apply (mem x).mp
  rw [h.eq_top _ hs hn]
  exact GKSubmodule.mem_top _

/-- The archimedean factor of an irreducible external tensor is irreducible. -/
theorem isIrreducible_left_of_externalTensor (h : (M.externalTensor σ).IsIrreducible) :
    M.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial (T ⊗[k] V) := (TensorProduct.comm k V T).toEquiv.symm.nontrivial
  have : Nontrivial V := TensorProduct.nontrivial_right (R := k) (M := T)
  have : Nontrivial T := TensorProduct.nontrivial_right (R := k) (M := V)
  obtain ⟨u, hu⟩ := exists_ne (0 : T)
  apply IsIrreducible.mk
  intro P hp
  let q : M.Hom (M.quotient P) :=
    ⟨LieSubmodule.Quotient.mk' P.toLieSubmodule, fun g v ↦ (M.quotient_ρ_apply_mk P g v).symm⟩
  let Q := q.tensor (Hom.trivial Ad (LinearMap.id : U →ₗ[k] U))
  have hp' : P.toLieSubmodule.toSubmodule ≠ ⊥ :=
    LieSubmodule.toSubmodule_injective.ne (GKSubmodule.toLieSubmodule_injective.ne hp)
  refine top_le_iff.mp fun v _ ↦ mem_of_quotient h
    (q.externalTensor_intertwines (Representation.IntertwiningMap.id σ)) hp'
    (fun x ↦ x ⊗ₜ[k] u) (fun _ hx ↦ tmul_ne_zero hx hu) ?_ v
  intro x
  change Q (x ⊗ₜ[k] u) = 0 ↔ x ∈ P
  simp only [Q, Hom.trivial_id, Hom.tensor_tmul, Hom.id_apply]
  have hq : q x = 0 ↔ x ∈ P := LieSubmodule.Quotient.mk_eq_zero P.toLieSubmodule
  rw [← hq]
  exact ⟨fun hx ↦ by_contra fun hn ↦ tmul_ne_zero hn hu hx, fun hx ↦ by
    rw [hx, TensorProduct.zero_tmul]⟩

/-- The other factor of an irreducible external tensor is irreducible as well. -/
theorem isIrreducible_right_of_externalTensor (h : (M.externalTensor σ).IsIrreducible) :
    σ.IsIrreducible := by
  have := h.nontrivial
  have : Nontrivial U := TensorProduct.nontrivial_right (R := k) (M := V) (N := T)
  have := (isIrreducible_left_of_externalTensor h).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨fun P ↦ or_iff_not_imp_left.mpr fun hp ↦ ?_⟩
  let Q := (Hom.id M).tensor (Hom.trivial Ad P.mkQ.toLinearMap)
  have hp' : P.toSubmodule ≠ ⊥ := Subrepresentation.toSubmodule_injective.ne hp
  refine top_le_iff.mp fun u _ ↦ mem_of_quotient h
    ((Hom.id M).externalTensor_intertwines P.mkQ) hp'
    (fun x ↦ v ⊗ₜ[k] (show T from x)) (fun _ hx ↦ tmul_ne_zero hv hx) ?_ u
  intro u
  change Q (v ⊗ₜ[k] (show T from u)) = 0 ↔ u ∈ P
  let w : TrivialLieModule k L (U ⧸ P.toSubmodule) := P.mkQ.toLinearMap u
  have hq : w = 0 ↔ u ∈ P := by
    change P.mkQ.toLinearMap u = 0 ↔ u ∈ P
    rw [Subrepresentation.toLinearMap_mkQ]
    exact Submodule.Quotient.mk_eq_zero P.toSubmodule
  have he := (Hom.id M).tensor_tmul (Hom.trivial Ad P.mkQ.toLinearMap) v (show T from u)
  rw [Hom.id_apply, Hom.trivial_apply] at he
  rw [show Q (v ⊗ₜ[k] (show T from u)) = v ⊗ₜ[k] w from he, ← hq]
  constructor
  · exact fun hu ↦ by_contra fun hn ↦ tmul_ne_zero hv hn hu
  · intro hu
    rw [hu, TensorProduct.tmul_zero]

end TauCeti.GKModule
