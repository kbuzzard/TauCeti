/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Tensor.Restricted.Equiv
import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Update

/-!
# Irreducibility at every place

An irreducible restricted tensor product over a field has irreducible local
factors, including at exceptional places where the reference vector may
vanish. If a factor has a proper nonzero subrepresentation, quotient that factor
and leave all the others unchanged. Two pure tensors differing at this one
place exhibit a nonzero map with nonzero kernel.
-/

public section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}

/-- Irreducibility of a restricted tensor product forces irreducibility of
every factor. No topology or dimension hypothesis is needed. -/
theorem IsIrreducible.of_restrictedTensor (h : (restrictedTensor ρ w hw).IsIrreducible)
    (j : ι) : (ρ j).IsIrreducible := by
  have := h.nontrivial
  obtain ⟨f, hf, hne⟩ := exists_forall_ne_zero k (w := w)
  have : Nontrivial (W j) := ⟨f j, 0, hne j⟩
  refine ⟨fun U ↦ or_iff_not_imp_right.mpr fun hu ↦ ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ U := by
    by_contra! e
    exact hu (top_le_iff.mp fun v _ ↦ e v)
  let P : ∀ i, Subrepresentation (ρ i) := Function.update (fun _ ↦ ⊥) j U
  have hj : P j = U := Function.update_self ..
  let q := IntertwiningMap.restrictedTensor (w' := fun i ↦ (P i).mkQ (w i)) hw
    (fun i ↦ (P i).mkQ)
    (Eventually.of_forall fun _ ↦ rfl)
  have hmem (x : W j) : q (tprodUpdate k f hf j x) = 0 ↔ x ∈ U := by
    unfold q
    rw [tprodUpdate_apply, IntertwiningMap.restrictedTensor_tprod, tprod_eq_zero_iff]
    simp only [Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ⟨j, by rwa [hj, Function.update_self]⟩⟩
    by_cases hij : i = j
    · subst i
      rwa [hj, Function.update_self] at hi
    · exact (hne i (by simpa [P, Function.update_of_ne hij] using hi)).elim
  have hq : q ≠ 0 := fun e ↦ hb ((hmem b).mp (DFunLike.congr_fun e _))
  have hinj := (IsIrreducible.injective_or_eq_zero q).resolve_right hq
  refine le_bot_iff.mp fun x hx ↦ ?_
  rw [Subrepresentation.mem_bot]
  apply tprodUpdate_injective (R := k) f hf j (fun i _ ↦ hne i)
  rw [map_zero]
  exact hinj (((hmem x).mpr hx).trans (map_zero q).symm)

end Representation
