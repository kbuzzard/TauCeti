/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.InfinitesimalWeight
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Existence of the identification at every archimedean label

Base change the pinned torus to the complex numbers through a prolongation of
the label. Conjugate it to the chosen torus and read the resulting identification
on characters, including on the central torus.
-/

public noncomputable section

open NumberField TauCeti
open scoped TensorProduct

namespace TauCeti.LanglandsDual.Labels

variable {K : Type} [Field K] {G : ReductiveCommHopfAlgCat.{0} K}
  (D : AbsoluteRootData G) {w : InfinitePlace K} (T : ArchimedeanTori G.obj.obj w)
  (σ : w.EmbeddingAt)

local notation "C" => AlgebraicClosure K

/-- Evaluating a character after changing the coefficients gives its original value. -/
private theorem point_mapAlgHom {k L X : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
    [Monoid X] (t : X →* Lˣ) (x : MonoidAlgebra k X) :
    DiagonalizableGroup.point (R := L) t (MonoidAlgebra.mapAlgHom X (Algebra.ofId k L) x) =
      DiagonalizableGroup.point (R := k) t x := by
  simpa only [DiagonalizableGroup.point_apply, MonoidAlgebra.mapAlgHom_ofId_apply,
    MonoidAlgebra.lift_apply', MonoidHom.comp_apply, Units.coeHom_apply] using
    MonoidAlgebra.lift_mapRingHom_algebraMap (S := L) ((Units.coeHom L).comp t) x

/-- The geometric model at the chosen extension of the ground embedding. -/
private def atEmbedding (τ : K →+* ℂ) :
    letI := τ.toAlgebra
    letI := (prolong τ).toAlgebra
    ℂ ⊗[K] G.obj.obj ≃ₐc[ℂ] ℂ ⊗[C] D.fiber.obj :=
  letI := τ.toAlgebra
  letI := (prolong τ).toAlgebra
  letI : IsScalarTower K C ℂ :=
    .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun (base_prolong τ) x).symm
  (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv K C G.obj.obj ℂ).symm.trans
    (D.fiber.modelEquiv.baseChange ℂ)

private theorem atEmbedding_one_tmul (τ : K →+* ℂ) (x : G.obj.obj) :
    letI := τ.toAlgebra
    letI := (prolong τ).toAlgebra
    atEmbedding D τ (1 ⊗ₜ[K] x) = 1 ⊗ₜ[C] D.fiber.modelEquiv (1 ⊗ₜ[K] x) := by
  let := τ.toAlgebra
  let := (prolong τ).toAlgebra
  rw [atEmbedding, BialgEquiv.trans_apply,
    Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul, BialgEquiv.baseChange_tmul]

/-- The torus of the absolute pinning in the complex group at a ground embedding. -/
private def atTorus (τ : K →+* ℂ) :
    letI := τ.toAlgebra
    SplitMaximalTorus ℂ (CommHopfAlgCat.baseChange (K := ℂ) G.obj.obj) D.rank :=
  letI := τ.toAlgebra
  letI := (prolong τ).toAlgebra
  (D.pinning.torus.baseChange ℂ).comapOfIso
    (_root_.CommHopfAlgCat.isoMk (atEmbedding D τ))

private theorem atTorus_apply (τ : K →+* ℂ) (x : G.obj.obj) :
    letI := τ.toAlgebra
    letI := (prolong τ).toAlgebra
    (atTorus D τ).coordinateMap.hom (1 ⊗ₜ[K] x) =
      MonoidAlgebra.mapAlgHom _ (Algebra.ofId C ℂ)
        (D.pinning.torus.coordinateMap.hom (D.fiber.modelEquiv (1 ⊗ₜ[K] x))) := by
  let := τ.toAlgebra
  let := (prolong τ).toAlgebra
  rw [atTorus, SplitMaximalTorus.hom_comapOfIso_coordinateMap,
    BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, _root_.CommHopfAlgCat.ofIso_apply]
  change (D.pinning.torus.baseChange ℂ).coordinateMap.hom
    (atEmbedding D τ (1 ⊗ₜ[K] x)) = _
  rw [atEmbedding_one_tmul, SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul]

private theorem atTorus_point (τ : K →+* ℂ)
    (t : Multiplicative D.character →* ℂˣ) :
    letI := τ.toAlgebra
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := ℂ) (A := G.obj.obj) (R := ℂ)).symm
      ((atTorus D τ).coordinateMap.hom.mapDomain (DiagonalizableGroup.pointsMulEquiv.symm
        (t.comp (AddEquiv.toMultiplicative
          D.model.characterEquiv.symm.toAddEquiv).toMonoidHom))) =
      absoluteTorus D τ t := by
  let := τ.toAlgebra
  let := (prolong τ).toAlgebra
  let : IsScalarTower K C ℂ :=
    .of_algebraMap_eq fun x ↦ (DFunLike.congr_fun (base_prolong τ) x).symm
  apply WithConv.ofConv_injective
  ext x
  rw [TauCeti.AlgHom.baseChangePointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
    atTorus_apply, DiagonalizableGroup.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
    point_mapAlgHom]
  rw [absoluteTorus_eq_torusAt, D.torusAt_apply, D.model.torusPoints_apply]
  have he : D.model.torusPointsMulEquiv t =
      (DiagonalizableGroup.pointsMulEquiv (R := C) (A := ℂ)).symm
      (t.comp (AddEquiv.toMultiplicative
        D.model.characterEquiv.symm.toAddEquiv).toMonoidHom) := by
    apply (DiagonalizableGroup.pointsMulEquiv (R := C) (A := ℂ)).injective
    rw [MulEquiv.apply_symm_apply]
    exact MonoidHom.ext fun y ↦ D.model.pointsMulEquiv_torusPointsMulEquiv t y.toAdd
  rw [he, DiagonalizableGroup.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv]

universe u

private theorem exists_conjugate_tori {k : Type u} [Field k] [IsAlgClosed k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r s : ℕ}
    (P : SplitMaximalTorus k H r) (U : SplitMaximalTorus k H s) :
    ∃ (g : WithConv (H →ₐ[k] k))
      (e : (ULift.{u} (Fin s) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)),
      ∀ t : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* kˣ,
        U.coordinateMap.hom.mapDomain (DiagonalizableGroup.pointsMulEquiv.symm
          (t.comp (AddEquiv.toMultiplicative e.toAddEquiv).toMonoidHom)) =
          g * P.coordinateMap.hom.mapDomain (DiagonalizableGroup.pointsMulEquiv.symm t) * g⁻¹ := by
  obtain ⟨g, hg⟩ := HopfIdeal.IsMaximalTorus.exists_conjugate_eq
    (H := FiniteTypeCommHopfAlgCat.of k H)
    P.isMaximalTorus_definingIdeal U.isMaximalTorus_definingIdeal
  rw [P.definingIdeal_eq_kerOfSurjective, U.definingIdeal_eq_kerOfSurjective] at hg
  let e := DiagonalizableGroup.characterEquivOfConjugate
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    (Y := Multiplicative (ULift.{u} (Fin s) →₀ ℤ))
    P.coordinateMap.hom U.coordinateMap.hom P.surjective U.surjective g hg.symm
  have he := DiagonalizableGroup.characterEquivOfConjugate_points
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    (Y := Multiplicative (ULift.{u} (Fin s) →₀ ℤ))
    P.coordinateMap.hom U.coordinateMap.hom P.surjective U.surjective g hg.symm
  refine ⟨g, (AddEquiv.toMultiplicative.symm e).toIntLinearEquiv, fun t ↦ ?_⟩
  have ha : (AddEquiv.toMultiplicative.symm e).toIntLinearEquiv.toAddEquiv =
      AddEquiv.toMultiplicative.symm e := AddEquiv.toIntLinearEquiv_toAddEquiv _
  rw [ha, Equiv.apply_symm_apply]
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using he k t

/-- At each archimedean label the torus identification with the absolute character
lattice exists, without assuming a compatibility datum. -/
theorem nonempty_identification : Nonempty (Identification D T σ) := by
  let := σ.val.toAlgebra
  let b := (TauCeti.AlgHom.baseChangePointsMulEquiv
    (k := K) (K := ℂ) (A := G.obj.obj) (R := ℂ)).symm
  obtain ⟨g, e, h⟩ := exists_conjugate_tori (atTorus D σ.val) (T.torus σ)
  refine ⟨⟨e.trans D.model.characterEquiv.symm, b g, ?_⟩⟩
  intro t
  have ht := congrArg b (h (t.comp (AddEquiv.toMultiplicative
    D.model.characterEquiv.symm.toAddEquiv).toMonoidHom))
  rw [map_mul, map_mul, map_inv] at ht
  rw [localTorus_apply, ← atTorus_point]
  exact ht

/-- Each local torus has the full absolute rank, including the central directions.
At a complex place this rank occurs at each of the two labels. -/
theorem rank_eq_absolute : T.rank = D.rank := by
  obtain ⟨j⟩ := nonempty_identification D T ⟨w.embedding, InfinitePlace.mk_embedding w⟩
  rw [← D.model.finrank_eq, ← j.lattice.finrank_eq]
  simp

end TauCeti.LanglandsDual.Labels
