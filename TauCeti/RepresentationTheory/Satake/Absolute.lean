/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.AbsoluteRootData.Torus
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Prolongation
public import TauCeti.RepresentationTheory.Satake.Parameter

/-!
# Identifying the two Borel pairs

Compare the Borel pair of an unramified place with the global pinning over the
same algebraic closure of the local field. A single geometric conjugation must
carry the Borel as well as its torus. Characters and cocharacters are identified
dually, using the actual character evaluations on torus points.
-/

public section

noncomputable section

open Field.absoluteGaloisGroup WithConv

namespace TauCeti.LanglandsDual.Satake

universe v w z

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {G : ReductiveCommHopfAlgCat.{0} K} (A : AbsoluteRootData.{0, v, w, z} G)
  (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

local notation "C" => AlgebraicClosure L
local notation "J" => WithConv (G.obj.obj →ₐ[K] C)

variable (P : BorelPair (k := L) (FiniteTypeCommHopfAlgCat.baseChange (K := L) G.obj))

/-- An identification induced by one conjugacy of Borel pairs. -/
structure Identification where
  /-- Pullback of the global characters to the local torus. -/
  character : A.character ≃ₗ[ℤ] CommHopfAlgCat.additiveCharacterGroup (k := L) P.torusObj.obj.obj
  /-- Equivariance on characters uses this very prolongation. -/
  character_equivariant : ∀ σ : Field.absoluteGaloisGroup L, ∀ x,
    character ((A.galoisAction (mapOfProlongation e σ)).val.weightEquiv x) = σ • character x
  /-- A point conjugating the chosen Borel pair to the local one. -/
  conjugator : J
  /-- The positive system goes to the positive system. -/
  borel : ∀ x : J, x ∈ A.borelAt e ↔
    conjugator * x * conjugator⁻¹ ∈
      (CommHopfAlgCat.quotientPointsHomOfBaseChange G.obj.obj P.borel C).range
  /-- The same conjugation induces the stated map on characters. -/
  torus : ∀ (t : Multiplicative A.character →* Cˣ)
    (z : WithConv (P.torusObj.obj →ₐ[L] C)),
    CommHopfAlgCat.quotientPointsHomOfBaseChange G.obj.obj P.torus C z =
        conjugator * A.torusAt e t * conjugator⁻¹ ↔
      ∀ x, MultiplicativeType.splitPointsMulEquiv C
        P.torusObj.property.multiplicativeType.span_groupLike_algebraicClosure_eq_top
        z (character x).toMul = t (Multiplicative.ofAdd x)

namespace Identification

variable {A e P} (d : Identification A e P)

/-- The map on cocharacters is forced by the pullback on characters, using
the evaluation pairing on the local torus and the absolute root datum. -/
def cocharacter : P.torusObj.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice ≃ₗ[ℤ]
    A.cocharacter :=
  (P.torusObj.toMultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual.trans
    d.character.dualMap).trans A.pairing.flip.toLinearMap.toPerfPair.symm

theorem cocharacter_eq_iff (y : P.torusObj.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice)
    (z : A.cocharacter) :
    d.cocharacter y = z ↔ ∀ x,
      P.torusObj.toMultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
        (d.character x) y = A.pairing.toLinearMap x z := by
  rw [cocharacter, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, DFunLike.ext_iff]
  simp [MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_apply]

/-- Pullback on characters is adjoint to transport on cocharacters. -/
theorem pairing (x : A.character)
    (y : P.torusObj.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice) :
    P.torusObj.toMultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing (d.character x) y =
      A.pairing.toLinearMap x (d.cocharacter y) :=
  (d.cocharacter_eq_iff y _).mp rfl x

/-- The Galois action on the cocharacter lattice uses the same prolongation
as the action on characters. -/
theorem equivariant (σ : Field.absoluteGaloisGroup L)
    (y : P.torusObj.toMultiplicativeTypeCommHopfAlgCat.cocharacterLattice) :
    d.cocharacter (σ • y) =
      A.pairing.flip.weightRepresentation (A.base.flip.basedAut.subtype.comp A.dualGaloisAction)
        (mapOfProlongation e σ) (d.cocharacter y) := by
  rw [d.cocharacter_eq_iff]
  intro x
  obtain ⟨x, rfl⟩ := (A.galoisAction (mapOfProlongation e σ)).val.weightEquiv.surjective x
  rw [d.character_equivariant]
  have h := A.pairing_invariant (mapOfProlongation e σ) x (d.cocharacter y)
  rw [RootPairing.weightRepresentation_apply] at h
  exact (P.torusObj.toMultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_galois_invariant
    σ (d.character x) y).trans ((d.pairing x y).trans h.symm)

end Identification

open Field absoluteGaloisGroup

variable {A e P} in
/-- Changing the prolongation acts on the two lattices by the two based
Galois actions. One conjugator realizes both the change of torus coordinates
and the comparison of Borel subgroups. -/
theorem Identification.exists_relabel (d : Identification A e P)
    (j : AlgebraicClosure K →ₐ[K] C) (σ : absoluteGaloisGroup K)
    (h : j.comp (toAlgEquiv σ).toAlgHom = e) :
    ∃ d' : Identification A j P,
      (∀ x, d'.character x = d.character ((A.galoisAction σ).val.weightEquiv.symm x)) ∧
      ∀ y, d'.cocharacter y = (A.dualGaloisAction σ).val.weightEquiv (d.cocharacter y) := by
  obtain ⟨g, hb, ht⟩ := A.exists_conj_borelPairAt σ e j fun x ↦ DFunLike.congr_fun h x
  let w := (A.galoisAction σ).val.weightEquiv
  refine ⟨⟨w.symm.trans d.character, ?_, d.conjugator * g, ?_, ?_⟩, fun _ ↦ rfl, ?_⟩
  · intro γ x
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← d.character_equivariant]
    congr 1
    apply w.injective
    rw [LinearEquiv.apply_symm_apply]
    let a := A.base.basedAut.subtype.comp A.galoisAction
    have he : mapOfProlongation e γ = σ⁻¹ * mapOfProlongation j γ * σ := by
      rw [← h, mapOfProlongation_comp_toAlgEquiv]
    change a (mapOfProlongation j γ) • x = a σ • a (mapOfProlongation e γ) • (a σ)⁻¹ • x
    rw [he, map_mul, map_mul, map_inv, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
  · intro x
    rw [hb, d.borel, mul_inv_rev]
    simp only [mul_assoc]
  · intro t' z
    let t := t'.comp (AddEquiv.toMultiplicative w.toAddEquiv).toMonoidHom
    have hh : g * A.torusAt j t' * g⁻¹ = A.torusAt e t :=
      ht t t' fun x ↦ congrArg t' (congrArg Multiplicative.ofAdd (w.apply_symm_apply x).symm)
    have ht' : d.conjugator * g * A.torusAt j t' * (d.conjugator * g)⁻¹ =
        d.conjugator * A.torusAt e t * d.conjugator⁻¹ := by
      rw [← hh, mul_inv_rev]
      simp only [mul_assoc]
    rw [ht', d.torus]
    conv_rhs => rw [(EquivLike.surjective w).forall]
    refine forall_congr' fun x ↦ ?_
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  · intro y
    rw [Identification.cocharacter_eq_iff]
    intro x
    obtain ⟨x, rfl⟩ := w.surjective x
    change P.torusObj.toMultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
      (d.character (w.symm (w x))) y = _
    rw [LinearEquiv.symm_apply_apply, d.pairing]
    have he := A.pairing_invariant σ x (d.cocharacter y)
    rw [RootPairing.weightRepresentation_apply, RootPairing.weightRepresentation_apply] at he
    exact he.symm

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- Local Satake data and the transport of their Borel pair into absolute coordinates. -/
structure UnramifiedData where
  /-- Local Borel pair, compatible integral model and Iwasawa decomposition. -/
  satake : SatakeData (FiniteTypeCommHopfAlgCat.baseChange (K := L) G.obj)
  /-- Identification of the local and absolute lattices for this prolongation. -/
  identify : Identification A e satake.pair

namespace UnramifiedData

variable {A e} (d : UnramifiedData A e)

/-- The restriction of an absolute dual torus point to local cocharacter coordinates. -/
def localPoint (t : Multiplicative A.cocharacter →* ℂˣ) : d.satake.dualTorus :=
  t.comp d.identify.cocharacter.toAddEquiv.toMultiplicative.toMonoidHom

@[simp]
theorem localPoint_apply (t : Multiplicative A.cocharacter →* ℂˣ)
    (y : Multiplicative d.satake.cocharacterLattice) :
    d.localPoint t y = t (Multiplicative.ofAdd (d.identify.cocharacter y.toAdd)) :=
  (rfl)

/-- The image of the valuation is fixed by the local Galois group on the absolute lattice. -/
theorem fixed_valuation (b : d.satake.pair.subgroup L) (σ : Field.absoluteGaloisGroup L) :
    A.pairing.flip.weightRepresentation
      (A.base.flip.basedAut.subtype.comp A.dualGaloisAction) (mapOfProlongation e σ)
      (d.identify.cocharacter (d.satake.valuation b).toAdd) =
        d.identify.cocharacter (d.satake.valuation b).toAdd :=
  (d.identify.equivariant σ _).symm.trans
    (congrArg d.identify.cocharacter (d.satake.smul_valuation b σ))

/-- Twisted torus conjugation by a dual point preserves the entire spherical
character. The argument works for every local Galois element, in particular
for a lift of geometric Frobenius. -/
theorem heckeCharacter_twist (σ : Field.absoluteGaloisGroup L)
    (t y : Multiplicative A.cocharacter →* ℂˣ) :
    let a := (A.pairing.flip.weightRepresentation
      (A.base.flip.basedAut.subtype.comp A.dualGaloisAction)).toMulAut
    d.satake.heckeCharacter (d.localPoint
      (y * t * (a.dualAction ℂˣ (mapOfProlongation e σ) y)⁻¹)) =
        d.satake.heckeCharacter (d.localPoint t) := by
  apply d.satake.heckeCharacter_congr
  intro b
  rw [localPoint_apply, localPoint_apply, mul_apply, mul_apply,
    inv_apply, MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
    toAdd_ofAdd, ← map_inv (mapOfProlongation e), d.fixed_valuation b σ⁻¹,
    mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The local point does not change when we move both the identification of
lattices and the global point by the same Galois element. -/
theorem exists_identification_localPoint_eq (j : AlgebraicClosure K →ₐ[K] C)
    (σ : absoluteGaloisGroup K) (h : j.comp (toAlgEquiv σ).toAlgHom = e) :
    ∃ I : Identification A j d.satake.pair,
      let a := (A.pairing.flip.weightRepresentation
        (A.base.flip.basedAut.subtype.comp A.dualGaloisAction)).toMulAut
      let d' : UnramifiedData A j := ⟨d.satake, I⟩
      ∀ t : Multiplicative A.cocharacter →* ℂˣ,
        d'.localPoint (a.dualAction ℂˣ σ t) = d.localPoint t := by
  obtain ⟨I, _, hv⟩ := d.identify.exists_relabel j σ h
  refine ⟨I, fun t ↦ MonoidHom.ext fun y ↦ ?_⟩
  rw [localPoint_apply, localPoint_apply, MonoidHom.dualAction_apply,
    Representation.toMulAut_symm_apply, RootPairing.weightRepresentation_apply,
    toAdd_ofAdd]
  let a := A.base.flip.basedAut.subtype.comp A.dualGaloisAction
  change t (.ofAdd (a σ⁻¹ • I.cocharacter y.toAdd)) = _
  rw [hv, map_inv]
  change t (.ofAdd ((a σ)⁻¹ • a σ • d.identify.cocharacter y.toAdd)) = _
  rw [inv_smul_smul]

end UnramifiedData

end TauCeti.LanglandsDual.Satake
