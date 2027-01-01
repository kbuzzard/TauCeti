/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.HodgeTate
import TauCeti.NumberTheory.GaloisRepresentation.DeRham.OfGL

/-!
# Labelled Hodge–Tate cocharacters of conjugate sections

Fix a faithful test. Its finite coefficient models can be compared in the
algebraic closure. They give the same subspaces in every degree. For two
conjugate sections the same point of the connected dual group transports
every weight space, so the cocharacter class is unchanged.

We use HT(χ_cyc) = +1. The eigenvalue in degree m is χ_cyc^m before
projection, giving twist −m for invariants and filtration index −m.
-/

public section

noncomputable section

open TauCeti.PointTopology Matrix Representation
open scoped MatrixGroups

namespace TauCeti.LanglandsDual.Presentation.Model

attribute [local instance 2000] Ring.toIntAlgebra

universe v w z

variable {k : Type} [Field k] {G : ReductiveCommHopfAlgCat.{0} k}
  {D : Presentation.{0, v, w, z} G}
  {s : D.Test} {p : ℕ} [Fact p.Prime] {ρ σ : D.Parameter (PadicAlgCl p)}
  {M : D.Model s p ρ} {N : D.Model s p σ} {Γ : Type*} [Monoid Γ] [TopologicalSpace Γ]
  {d : Γ →ₜ* Field.absoluteGaloisGroup k}
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-- An equivalence of the two multiplicative group representations which carries
the entire labelled grading to the new one transports the Hodge–Tate condition.
The two faithful tests and the two restrictions may differ. -/
theorem IsHodgeTateCocharacter.of_equiv {t : D.Test} {P : D.Model t p σ}
    {Γ' : Type*} [Monoid Γ'] [TopologicalSpace Γ']
    {d' : Γ' →ₜ* Field.absoluteGaloisGroup k}
    {j' : Γ' →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    {μ ν : D.DualCocharacter ℂ_[p]} (h : M.IsHodgeTateCocharacter d j μ)
    (e : Representation.Equiv ((s.normalRep ℂ_[p]).comp (DualCocharacter.points μ))
      ((t.normalRep ℂ_[p]).comp (DualCocharacter.points ν)))
    (he : ∀ m, (j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m).map
      e.toLinearEquiv.toLinearMap = j'.framedHodgeTateSpace (P.matrices.comp d').toMonoidHom m) :
    P.IsHodgeTateCocharacter d' j' ν := by
  rw [P.isHodgeTateCocharacter_iff_forall]
  intro m
  rw [← he, (M.isHodgeTateCocharacter_iff_forall _ _ _).mp h m]
  apply Submodule.comap_injective_of_surjective e.toLinearEquiv.surjective
  rw [Submodule.comap_map_eq_of_injective e.toLinearEquiv.injective]
  exact Submodule.ext fun _ ↦ e.apply_mem_weightSpace_iff.symm

/-- A single point carrying all the labelled subspaces to those of another model
also conjugates the Hodge–Tate cocharacters. We use HT(χ_cyc) = +1. -/
theorem IsHodgeTateCocharacter.conj {μ : D.DualCocharacter ℂ_[p]}
    (h : M.IsHodgeTateCocharacter d j μ) (y : D.Points ℂ_[p])
    (he : ∀ m, (j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m).map
      (s.normalRep ℂ_[p] y) = j.framedHodgeTateSpace (N.matrices.comp d).toMonoidHom m) :
    N.IsHodgeTateCocharacter d j (DualCocharacter.conj μ y) := by
  let r := s.normalRep ℂ_[p]
  refine h.of_equiv (.mk (.ofBijective (r y) (r.apply_bijective y)) ?_) he
  intro z
  change r y * r (DualCocharacter.points μ z) =
    r (DualCocharacter.points (DualCocharacter.conj μ y) z) * r y
  rw [DualCocharacter.points_conj_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- At a fixed label the framed subspace can be computed after extending the
coefficients to the algebraic closure. With HT(χ_cyc) = +1, the eigenvalue is
χ_cyc^m, the invariant twist is −m and the filtration index is −m. -/
theorem framedHodgeTateSpace_eq_linear (M : D.Model s p ρ) (m : ℤ) :
    j.framedHodgeTateSpace (M.matrices.comp d).toMonoidHom m =
      j.framedHodgeTateSpace ((D.linear s ρ).comp d).toMonoidHom m := by
  rw [← j.framedHodgeTateSpace_baseChange (PadicAlgCl p) (M.matrices.comp d).toMonoidHom]
  exact congrArg (fun u ↦ j.framedHodgeTateSpace u m)
    (MonoidHom.ext fun g ↦ M.agrees (d g))

/-- Changing the finite coefficient field of a fixed test preserves the labelled
cocharacter itself, including when the fields are incomparable. -/
theorem isHodgeTateCocharacter_iff_of_model (M N : D.Model s p ρ)
    (μ : D.DualCocharacter ℂ_[p]) :
    M.IsHodgeTateCocharacter d j μ ↔ N.IsHodgeTateCocharacter d j μ := by
  rw [M.isHodgeTateCocharacter_iff_forall, N.isHodgeTateCocharacter_iff_forall]
  refine forall_congr' fun m ↦ ?_
  rw [M.framedHodgeTateSpace_eq_linear, N.framedHodgeTateSpace_eq_linear]

/-- The same comparison holds for any finite model of a conjugate section
in this faithful test. The coefficient fields need not be nested. -/
theorem Compares.of_classOf_eq {χ : D.absolute.character} (h : M.Compares d j χ)
    (N : D.Model s p σ)
    (he : SemidirectProduct.ContinuousLift.classOf ρ = SemidirectProduct.ContinuousLift.classOf σ) :
    N.Compares d j χ := by
  obtain ⟨x, hx⟩ := (D.classOf_eq_iff_linear s ρ σ).mp he
  let a := s.realize (PadicAlgCl p) (_root_.SemidirectProduct.inl x)
  let f := IsScalarTower.toAlgHom ℚ (PadicAlgCl p) ℂ_[p]
  let y := (f.restrictScalars ℤ).mapValue x
  have hy : GeneralLinearGroup.map (algebraMap (PadicAlgCl p) ℂ_[p]) a =
      s.realize ℂ_[p] (_root_.SemidirectProduct.inl y) :=
    (s.realize_mapValue f (_root_.SemidirectProduct.inl x)).symm
  obtain ⟨hd, μ, hμ, hcl⟩ := (M.compares_iff d j χ).mp h
  rw [N.compares_iff]
  refine ⟨?_, DualCocharacter.conj μ y, hμ.conj y ?_,
    (DualCocharacter.classOf_conj _ _).trans hcl⟩
  · rw [ContinuousRep.toRepresentation_ofFramed] at hd ⊢
    refine (isDeRham_ofGL_iff_of_intertwiner p j
      (u := (M.matrices.comp d).toMonoidHom) (v := (N.matrices.comp d).toMonoidHom) a ?_).mp hd
    intro g
    exact (congrArg (a * ·) (M.agrees (d g))).trans
      ((hx (d g)).trans (congrArg (· * a) (N.agrees (d g)).symm))
  · intro m
    rw [framedHodgeTateSpace_eq_linear, framedHodgeTateSpace_eq_linear,
      s.normalRep_apply ℂ_[p] y, ← hy]
    exact j.map_framedHodgeTateSpace (r' := ((D.linear s σ).comp d).toMonoidHom)
      (r := ((D.linear s ρ).comp d).toMonoidHom) a (fun g ↦ hx (d g)) m

/-- Conjugating the Galois section and changing coefficient models preserve
the comparison in both directions. -/
theorem compares_iff_of_conjugate (M : D.Model s p ρ) (N : D.Model s p σ)
    (he : SemidirectProduct.ContinuousLift.classOf ρ = SemidirectProduct.ContinuousLift.classOf σ)
    (χ : D.absolute.character) :
    M.Compares d j χ ↔ N.Compares d j χ :=
  ⟨fun h ↦ h.of_classOf_eq N he, fun h ↦ h.of_classOf_eq M he.symm⟩

/-- For a fixed faithful test the comparison is independent of the coefficient model. -/
theorem compares_iff_of_model (M N : D.Model s p ρ) (χ : D.absolute.character) :
    M.Compares d j χ ↔ N.Compares d j χ :=
  compares_iff_of_conjugate M N rfl χ

end TauCeti.LanglandsDual.Presentation.Model
