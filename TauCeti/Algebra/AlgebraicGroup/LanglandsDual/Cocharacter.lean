/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.DualGroup
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.WeylConjugacy

/-!
# Algebraic cocharacters of the dual group

Use the same integral identification of the character lattice with the
cocharacters of the pinned dual for the real and Hodge–Tate comparisons
of Buzzard–Gee, Conjecture 3.2.1.
-/

public section

noncomputable section

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance 2000] Ring.toIntAlgebra

universe u v

private theorem conjCocharacter_eq_comp {S : Type v} [CommRing S] (H : CommHopfAlgCat.{v} S)
    (μ : H →ₐc[S] LaurentPolynomial S) (g : WithConv (H →ₐ[S] S)) :
    μ.conjCocharacter g = μ.comp (H.innerConjugationIso g).hom.hom := by
  rw [_root_.CommHopfAlgCat.innerConjugationIso_hom_hom, BialgHom.conjCocharacter_def]

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation G)
  (R : Type v) [CommRing R]

/-- An algebraic cocharacter of the connected dual after extending scalars to `R`. -/
abbrev DualCocharacter :=
  CommHopfAlgCat.baseChange (K := R) D.dualGroup →ₐc[R] LaurentPolynomial R

/-- The cocharacter corresponding to an integral weight on the absolute torus. -/
def weightCocharacter (x : D.absolute.character) : D.DualCocharacter R :=
  (D.model.cocharacter x).baseChangeCocharacter R

variable {D R}

/-- The cocharacter evaluated on points of the original integral model. -/
def DualCocharacter.points (μ : D.DualCocharacter R) : Rˣ →* D.Points R :=
  (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := R) (A := D.dualGroup)
    (R := R)).symm.toMonoidHom.comp (Cocharacter.pointsHom R μ)

/-- Conjugacy here is by points of the connected dual group. -/
def DualCocharacter.classOf (μ : D.DualCocharacter R) :
    CocharacterClass (CommHopfAlgCat.baseChange (K := R) D.dualGroup) :=
  CocharacterClass.ofHom (_root_.CommHopfAlgCat.ofHom μ)

namespace DualCocharacter

theorem points_apply (μ : D.DualCocharacter R) (u : Rˣ) :
    points μ u = (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := R)
      (A := D.dualGroup) (R := R)).symm (Cocharacter.pointsHom R μ u) :=
  (rfl)

/-- Conjugate an algebraic cocharacter by one point of the connected dual group. -/
def conj (μ : D.DualCocharacter R) (g : D.Points R) : D.DualCocharacter R :=
  μ.conjCocharacter (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := R)
    (A := D.dualGroup) (R := R) g)

@[simp]
theorem points_conj_apply (μ : D.DualCocharacter R) (g : D.Points R) (t : Rˣ) :
    points (conj μ g) t = g * points μ t * g⁻¹ := by
  apply (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := R) (A := D.dualGroup) (R := R)).injective
  simp only [points, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, map_mul, map_inv, conj, BialgHom.pointsHom_conjCocharacter,
    Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- One value at a unit of infinite order determines the algebraic cocharacter. -/
theorem eq_of_points_eq [IsDomain R] {μ ν : D.DualCocharacter R} {z : Rˣ}
    (hz : ¬IsOfFinOrder z) (h : points μ z = points ν z) : μ = ν := by
  rw [points_apply, points_apply] at h
  exact BialgHom.eq_of_pointsHom_eq (A := R) Function.injective_id hz
    (MulEquiv.injective _ h)

/-- Equality of classes requires a single conjugation over the given coefficient ring. -/
theorem classOf_eq_classOf_iff (μ ν : D.DualCocharacter R) :
    classOf μ = classOf ν ↔ ∃ g : D.Points R, μ = conj ν g := by
  rw [eq_comm, classOf, classOf, CocharacterClass.ofHom_eq_ofHom_iff]
  refine (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := R) (A := D.dualGroup)
    (R := R)).toEquiv.exists_congr_right.symm.trans (exists_congr fun g ↦ ?_)
  rw [eq_comm, conj, conjCocharacter_eq_comp (CommHopfAlgCat.baseChange (K := R) D.dualGroup)]
  erw [_root_.CommHopfAlgCat.smul_hom_def]
  refine ⟨congrArg _root_.CommHopfAlgCat.Hom.hom, fun h ↦ ?_⟩
  apply _root_.CommHopfAlgCat.hom_ext
  exact h

/-- For a unit of infinite order, conjugacy of the two values already detects
equality of algebraic cocharacter classes. -/
theorem classOf_eq_iff_isConj [IsDomain R] (μ ν : D.DualCocharacter R) {z : Rˣ}
    (hz : ¬IsOfFinOrder z) :
    classOf μ = classOf ν ↔ IsConj (points μ z) (points ν z) := by
  rw [classOf_eq_classOf_iff, isConj_comm, isConj_iff]
  refine exists_congr fun g ↦ ?_
  rw [← points_conj_apply]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ eq_of_points_eq hz h.symm⟩

@[simp]
theorem classOf_conj (μ : D.DualCocharacter R) (g : D.Points R) :
    classOf (conj μ g) = classOf μ :=
  (classOf_eq_classOf_iff _ _).mpr ⟨g, rfl⟩

end DualCocharacter

variable (D R)

/-- Evaluation of a weight cocharacter is given by the integral lattice pairing. -/
theorem points_weightCocharacter (x : D.absolute.character) :
    DualCocharacter.points (D.weightCocharacter R x) = D.model.cocharacterPoints x := by
  apply MonoidHom.ext
  intro u
  rw [DualCocharacter.points, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_eq, weightCocharacter, ← D.model.pointsHom_cocharacter]
  exact (Cocharacter.baseChangePointsMulEquiv_pointsHom (S := R) (D.model.cocharacter x) u).symm

variable (R : Type) [CommRing R]

/-- The predicted class over the coefficient ring is the scalar extension of the
cocharacter class over the integers. -/
theorem classOf_weightCocharacter (x : D.absolute.character) :
    DualCocharacter.classOf (D.weightCocharacter R x) =
      CocharacterClass.baseChange R (CocharacterClass.ofHom (G := D.dualGroup)
        (_root_.CommHopfAlgCat.ofHom (D.model.cocharacter x))) := by
  rw [DualCocharacter.classOf, weightCocharacter, CocharacterClass.baseChange_ofHom,
    _root_.CommHopfAlgCat.hom_ofHom]

/-- A single point of the integral dual group realizes a Weyl element on
all the algebraic cocharacters over the coefficient ring. -/
theorem exists_conj_weightCocharacter (w : D.absolute.pairing.weylGroup) :
    ∃ g : D.Points ℤ, ∀ x : D.absolute.character,
      D.weightCocharacter R (w.val.weightMap x) =
        DualCocharacter.conj (D.weightCocharacter R x) (AlgHom.mapValue (Algebra.ofId ℤ R) g) := by
  obtain ⟨g, -, hg⟩ := D.model.exists_cocharacter_weightMap_eq_conjCocharacter w
  refine ⟨g, fun x ↦ ?_⟩
  rw [weightCocharacter, hg, conjCocharacter_eq_comp D.dualGroup,
    BialgHom.baseChangeCocharacter_comp, ← CommHopfAlgCat.hom_baseChangeMap,
    ← GaloisPoints.conjIso_ofRational, GaloisPoints.conjIso_def,
    DualCocharacter.conj, conjCocharacter_eq_comp (CommHopfAlgCat.baseChange (K := R) D.dualGroup),
    weightCocharacter, GaloisPoints.baseChangeEquiv_ofRational, AlgHom.pointsBaseChange_def,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The class of the predicted cocharacter is independent of the representative
of the integral infinitesimal weight in its Weyl orbit. -/
@[simp]
theorem classOf_weightCocharacter_weyl (w : D.absolute.pairing.weylGroup)
    (x : D.absolute.character) :
    DualCocharacter.classOf (D.weightCocharacter R (w.val.weightMap x)) =
      DualCocharacter.classOf (D.weightCocharacter R x) := by
  obtain ⟨g, hg⟩ := D.exists_conj_weightCocharacter R w
  rw [hg, DualCocharacter.classOf_conj]

end TauCeti.LanglandsDual.Presentation
