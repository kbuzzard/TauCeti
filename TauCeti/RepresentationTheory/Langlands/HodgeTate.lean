/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.Cocharacter
public import TauCeti.RepresentationTheory.Langlands.LinearTest
public import TauCeti.NumberTheory.GaloisRepresentation.DeRham
public import TauCeti.NumberTheory.GaloisRepresentation.LabelledHodgeTate
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Points
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# De Rhamness and the labelled cocharacter in a faithful representation

A section in the Galois form can be evaluated in a rational closed immersion
of the finite form. Its matrices must descend to a common finite coefficient
field. The cocharacter is characterized by the graded subspaces of the local
restriction. Its conjugacy class is compared with a lattice weight in the
pinned dual group, as in Buzzard and Gee, Conjecture 3.2.1 and Remark 3.2.3.
-/

public section

noncomputable section

open TauCeti.PointTopology Matrix
open scoped SemidirectProduct

namespace TauCeti.LanglandsDual.Presentation

-- Keep the ℤ-algebra structure on ℂₚ the same in point evaluation and in the
-- representation of the normal subgroup of the semidirect product.
attribute [local instance 2000] Ring.toIntAlgebra

universe v w z

variable {k : Type} [Field k] {G : ReductiveCommHopfAlgCat.{0} k}
  (D : Presentation.{0, v, w, z} G)

variable (s : D.Test) (p : ℕ) [Fact p.Prime] (ρ : D.Parameter (PadicAlgCl p))

namespace Model

variable {D s p ρ} (M : D.Model s p ρ) {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ]
  (d : Γ →ₜ* Field.absoluteGaloisGroup k)
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

/-- The Hodge–Tate cocharacter is specified independently of the lattice prediction.
We use HT(χ_cyc) = +1. In grade m take the χ_cyc^m eigenspace
before projection, equivalently invariants after twisting by −m. This corresponds
to filtration index −m. -/
def IsHodgeTateCocharacter (μ : D.DualCocharacter ℂ_[p]) : Prop :=
  ∀ m, j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m =
    Representation.weightSpace ((s.normalRep ℂ_[p]).comp (DualCocharacter.points μ))
      ((Units.coeHom ℂ_[p]).comp ((MonoidHom.id (ℂ_[p])ˣ) ^ m))

theorem isHodgeTateCocharacter_iff_forall (μ : D.DualCocharacter ℂ_[p]) :
    M.IsHodgeTateCocharacter d j μ ↔
      ∀ m, j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m =
        Representation.weightSpace ((s.normalRep ℂ_[p]).comp (DualCocharacter.points μ))
          ((Units.coeHom ℂ_[p]).comp ((MonoidHom.id (ℂ_[p])ˣ) ^ m)) :=
  Iff.rfl

/-- De Rhamness and equality of the two labelled conjugacy classes.
For HT(χ_cyc) = +1 the weight-m eigencondition uses χ_cyc^m before projection,
equivalently invariants after twisting by −m. The filtration index is −m. -/
def Compares (x : D.absolute.character) : Prop :=
  Representation.IsDeRham p j
    ((ContinuousRep.ofFramed (M.matrices.comp d)).toRepresentation.restrictScalars ℚ_[p]) ∧
      ∃ μ : D.DualCocharacter ℂ_[p], M.IsHodgeTateCocharacter d j μ ∧
        DualCocharacter.classOf μ = DualCocharacter.classOf (D.weightCocharacter ℂ_[p] x)

theorem compares_iff (x : D.absolute.character) :
    M.Compares d j x ↔
      Representation.IsDeRham p j
        ((ContinuousRep.ofFramed (M.matrices.comp d)).toRepresentation.restrictScalars ℚ_[p]) ∧
          ∃ μ : D.DualCocharacter ℂ_[p], M.IsHodgeTateCocharacter d j μ ∧
            DualCocharacter.classOf μ = DualCocharacter.classOf (D.weightCocharacter ℂ_[p] x) :=
  Iff.rfl

/-- The graded subspaces are simultaneous eigenspaces for all points of the cocharacter. -/
theorem isHodgeTateCocharacter_iff (μ : D.DualCocharacter ℂ_[p]) :
    M.IsHodgeTateCocharacter d j μ ↔ ∀ m v,
      v ∈ j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m ↔
        ∀ t : ℂ_[p]ˣ, s.normalRep ℂ_[p] (DualCocharacter.points μ t) v =
          ((t ^ m : ℂ_[p]ˣ) : ℂ_[p]) • v := by
  unfold IsHodgeTateCocharacter
  refine forall_congr' fun m ↦ ?_
  rw [Submodule.ext_iff]
  refine forall_congr' fun v ↦ iff_congr Iff.rfl ?_
  exact Representation.mem_weightSpace

/-- A change of representative of the predicted class leaves the comparison unchanged. -/
theorem compares_iff_of_classOf_eq {x y : D.absolute.character}
    (h : DualCocharacter.classOf (D.weightCocharacter ℂ_[p] x) =
      DualCocharacter.classOf (D.weightCocharacter ℂ_[p] y)) :
    M.Compares d j x ↔ M.Compares d j y := by
  unfold Compares
  rw [h]

/-- The equivalent test on graded subspaces uses one element of the connected dual group for the
entire grading. In particular, the conjugating element cannot depend on the weight. -/
theorem compares_iff_exists_conj (x : D.absolute.character) :
    M.Compares d j x ↔
      Representation.IsDeRham p j
        ((ContinuousRep.ofFramed (M.matrices.comp d)).toRepresentation.restrictScalars ℚ_[p]) ∧
        ∃ g : D.Points ℂ_[p], ∀ m v,
          v ∈ j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m ↔
            ∀ t : ℂ_[p]ˣ, s.normalRep ℂ_[p] (g * D.model.cocharacterPoints x t * g⁻¹) v =
              ((t ^ m : ℂ_[p]ˣ) : ℂ_[p]) • v := by
  unfold Compares
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨μ, hμ, h⟩
    obtain ⟨g, rfl⟩ := (DualCocharacter.classOf_eq_classOf_iff _ _).mp h
    refine ⟨g, ?_⟩
    simpa only [DualCocharacter.points_conj_apply, points_weightCocharacter] using
      (M.isHodgeTateCocharacter_iff d j _).mp hμ
  · rintro ⟨g, hg⟩
    refine ⟨DualCocharacter.conj (D.weightCocharacter ℂ_[p] x) g, ?_,
      DualCocharacter.classOf_conj _ _⟩
    rw [isHodgeTateCocharacter_iff]
    simpa only [DualCocharacter.points_conj_apply, points_weightCocharacter] using hg

/-- Transport by a Weyl element preserves the comparison for the same label. -/
theorem compares_iff_of_weyl (w : D.absolute.pairing.weylGroup) (x : D.absolute.character) :
    M.Compares d j (w.val.weightMap x) ↔ M.Compares d j x :=
  M.compares_iff_of_classOf_eq d j (D.classOf_weightCocharacter_weyl ℂ_[p] w x)

namespace IsHodgeTateCocharacter

variable {M d j} {μ ν : D.DualCocharacter ℂ_[p]}

/-- For fixed test data, the labelled subspaces are the algebraic weight spaces of
the test representation restricted to the connected group. -/
theorem eq_cocharacterWeightSpace (h : M.IsHodgeTateCocharacter d j μ) :
    let _ := GeneralLinear.corestrictStandardComodule ℂ_[p] s.dim (s.normalCoord ℂ_[p])
    j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom =
      μ.cocharacterWeightSpace (Fin s.dim → ℂ_[p]) := by
  let _ := GeneralLinear.corestrictStandardComodule ℂ_[p] s.dim (s.normalCoord ℂ_[p])
  funext m
  rw [h m, μ.cocharacterWeightSpace_eq_iInf_eigenspace (Fin s.dim → ℂ_[p]),
    Representation.weightSpace_eq_iInf_eigenspace]
  refine iInf_congr fun t ↦ ?_
  rw [s.basePointsRepresentation_normalCoord ℂ_[p]]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, pow_apply, MonoidHom.id_apply,
    DualCocharacter.points_apply]

/-- The labelled subspaces give an internal direct sum of the entire test space. -/
theorem isInternal (h : M.IsHodgeTateCocharacter d j μ) :
    DirectSum.IsInternal
      (j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom) := by
  let _ := GeneralLinear.corestrictStandardComodule ℂ_[p] s.dim (s.normalCoord ℂ_[p])
  rw [h.eq_cocharacterWeightSpace]
  exact μ.isInternal_cocharacterWeightSpace _

/-- Faithfulness on points gives uniqueness of the cocharacter itself for fixed test data. -/
theorem unique (hμ : M.IsHodgeTateCocharacter d j μ)
    (hν : M.IsHodgeTateCocharacter d j ν) : μ = ν := by
  let _ := GeneralLinear.corestrictStandardComodule ℂ_[p] s.dim (s.normalCoord ℂ_[p])
  refine BialgHom.eq_of_injective_basePointsRepresentation_of_cocharacterWeightSpace_le
    (Fin s.dim → ℂ_[p]) ?_
    (hμ.eq_cocharacterWeightSpace.symm.trans hν.eq_cocharacterWeightSpace).le
  intro x y he
  rw [s.basePointsRepresentation_normalCoord ℂ_[p],
    s.basePointsRepresentation_normalCoord ℂ_[p]] at he
  exact (AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := ℂ_[p]) (A := D.dualGroup)
    (R := ℂ_[p])).symm.injective (s.normalRep_injective ℂ_[p] he)

/-- Once the labelled grading has been realized, any candidate must be this
cocharacter. One only has to check de Rhamness and compare its conjugacy class. -/
theorem compares_iff (hμ : M.IsHodgeTateCocharacter d j μ) (x : D.absolute.character) :
    M.Compares d j x ↔
      Representation.IsDeRham p j
        ((ContinuousRep.ofFramed (M.matrices.comp d)).toRepresentation.restrictScalars ℚ_[p]) ∧
        DualCocharacter.classOf μ = DualCocharacter.classOf (D.weightCocharacter ℂ_[p] x) := by
  unfold Compares
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨μ, hμ, h⟩⟩
  rintro ⟨ν, hν, he⟩
  rwa [hμ.unique hν]

end IsHodgeTateCocharacter

variable {M d j} in
/-- Two predictions for the same test data necessarily give the same cocharacter class. -/
theorem Compares.classOf_eq {x y : D.absolute.character}
    (hx : M.Compares d j x) (hy : M.Compares d j y) :
    DualCocharacter.classOf (D.weightCocharacter ℂ_[p] x) =
      DualCocharacter.classOf (D.weightCocharacter ℂ_[p] y) := by
  obtain ⟨_, μ, hμ, he⟩ := hx
  exact he.symm.trans ((hμ.compares_iff y).mp hy).2

end Model

end TauCeti.LanglandsDual.Presentation
