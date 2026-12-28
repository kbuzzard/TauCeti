/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.MaximalTorus
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Descent

/-!
# Reparametrizing geometric tori at an infinite place

A change of presentation of the same tori preserves the differential of
each integral character, with separate coordinates at the two embeddings
of a complex place.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti.ArchimedeanTori

variable {K H : Type} [Field K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H] {w : InfinitePlace K} (T U : ArchimedeanTori H w)

/-- A change of torus coordinates that preserves the embedding of each torus. -/
structure Reparametrization where
  /-- Transport on integral characters at one label. -/
  lattice : w.EmbeddingAt → (ULift.{0} (Fin T.rank) →₀ ℤ) ≃ₗ[ℤ] (ULift.{0} (Fin U.rank) →₀ ℤ)
  /-- Compatibility on the restrictions of regular functions. -/
  compatible : ∀ σ : w.EmbeddingAt,
    letI := σ.val.toAlgebra
    (MonoidAlgebra.mapDomainBialgHom ℂ
      (AddEquiv.toMultiplicative (lattice σ).toAddEquiv).toMonoidHom).comp
        (T.torus σ).coordinateMap.hom = (U.torus σ).coordinateMap.hom

private theorem existsUnique_coordEquiv (σ : w.EmbeddingAt) (h :
    letI := σ.val.toAlgebra
    (T.torus σ).definingIdeal = (U.torus σ).definingIdeal) :
    letI := σ.val.toAlgebra
    ∃! e : Multiplicative (ULift.{0} (Fin T.rank) →₀ ℤ) ≃*
        Multiplicative (ULift.{0} (Fin U.rank) →₀ ℤ),
      (MonoidAlgebra.mapDomainBialgHom ℂ e.toMonoidHom).comp
        (T.torus σ).coordinateMap.hom = (U.torus σ).coordinateMap.hom := by
  let := σ.val.toAlgebra
  refine BialgHom.existsUnique_mulEquiv_mapDomainBialgHom_comp_eq_of_surjective
    (U.torus σ).coordinateMap.hom (T.torus σ).coordinateMap.hom
    (U.torus σ).surjective (T.torus σ).surjective ?_
  intro a b
  rw [← sub_eq_zero, ← map_sub, ← SplitMaximalTorus.mem_definingIdeal, h,
    SplitMaximalTorus.mem_definingIdeal, map_sub, sub_eq_zero]

/-- A change of coordinates cannot change the embedded subgroup at any label. -/
theorem Reparametrization.definingIdeal_eq {T U : ArchimedeanTori H w} (e : T.Reparametrization U)
    (σ : w.EmbeddingAt) :
    letI := σ.val.toAlgebra
    (T.torus σ).definingIdeal = (U.torus σ).definingIdeal := by
  let := σ.val.toAlgebra
  apply SetLike.ext
  intro a
  rw [SplitMaximalTorus.mem_definingIdeal, SplitMaximalTorus.mem_definingIdeal, ← e.compatible,
    BialgHom.comp_apply]
  let u := AddEquiv.toMultiplicative (e.lattice σ).toAddEquiv
  have hi : Function.Injective (MonoidAlgebra.mapDomainBialgHom ℂ u.toMonoidHom) :=
    MonoidAlgebra.mapDomain_injective u.injective
  exact (map_eq_zero_iff _ hi).symm

instance : Subsingleton (T.Reparametrization U) where
  allEq e e' := by
    have h (σ : w.EmbeddingAt) : e.lattice σ = e'.lattice σ := by
      let := σ.val.toAlgebra
      have hu := T.existsUnique_coordEquiv U σ (e.definingIdeal_eq σ)
      have hv : AddEquiv.toMultiplicative (e.lattice σ).toAddEquiv =
          AddEquiv.toMultiplicative (e'.lattice σ).toAddEquiv :=
        hu.unique (e.compatible σ) (e'.compatible σ)
      exact LinearEquiv.ext fun x ↦ DFunLike.congr_fun (AddEquiv.toMultiplicative.injective hv) x
    cases e
    cases e'
    congr
    exact funext h

/-- Integral reparametrization is equivalent to equality of the embedded tori. -/
theorem nonempty_reparametrization_iff :
    Nonempty (T.Reparametrization U) ↔ ∀ σ : w.EmbeddingAt,
      letI := σ.val.toAlgebra
      (T.torus σ).definingIdeal = (U.torus σ).definingIdeal := by
  refine ⟨fun ⟨e⟩ ↦ e.definingIdeal_eq, fun h ↦ ?_⟩
  choose e he using fun σ ↦ (T.existsUnique_coordEquiv U σ (h σ)).exists
  refine ⟨fun σ ↦ (AddEquiv.toMultiplicative.symm (e σ)).toIntLinearEquiv, fun σ ↦ ?_⟩
  have ha : (AddEquiv.toMultiplicative.symm (e σ)).toIntLinearEquiv.toAddEquiv =
      AddEquiv.toMultiplicative.symm (e σ) := AddEquiv.toIntLinearEquiv_toAddEquiv _
  rw [ha, Equiv.apply_symm_apply]
  exact he σ

namespace Reparametrization

variable {T U} (e : T.Reparametrization U)

/-- Simultaneous transport, with no permutation of the labels. -/
def weights : T.Weight ≃ₗ[ℤ] U.Weight :=
  LinearEquiv.piCongrRight e.lattice

@[simp]
theorem weights_apply (m : T.Weight) (σ : w.EmbeddingAt) :
    e.weights m σ = e.lattice σ (m σ) :=
  (rfl)

/-- Tangents having the same image in the geometric Lie algebra correspond
under the coordinate change on the tori. -/
theorem tangent_eq (σ : w.EmbeddingAt) (x : T.LocalTangent) (y : U.LocalTangent)
    (h : T.tangentInclusion σ x = U.tangentInclusion σ y) :
    x = derivationCompLieHom (B := ℂ) (MonoidAlgebra.mapDomainBialgHom ℂ
      (AddEquiv.toMultiplicative (e.lattice σ).toAddEquiv).toMonoidHom) y := by
  let := σ.val.toAlgebra
  apply T.tangentInclusion_injective σ
  rw [h, tangentInclusion_apply, tangentInclusion_apply, ← LieHom.comp_apply,
    ← derivationCompLieHom_comp, e.compatible]

/-- The character and tangent transport together, so their pairing is unchanged. -/
theorem differential_eq (m : T.Weight) (x : T.Tangent) (y : U.Tangent)
    (h : ∀ σ, T.tangentInclusion σ (x σ) = U.tangentInclusion σ (y σ)) :
    T.differential m x = U.differential (e.weights m) y := by
  rw [differential_apply, differential_apply]
  refine finsum_congr fun σ ↦ ?_
  rw [e.tangent_eq σ (x σ) (y σ) (h σ), derivationCompLieHom_apply,
    algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    MonoidAlgebra.mapDomainBialgHom_single, weights_apply]
  rfl

end Reparametrization

end TauCeti.ArchimedeanTori
