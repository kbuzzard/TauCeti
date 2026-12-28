/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.LGroup
public import TauCeti.Topology.Algebra.Group.Semidirect.SectionConjugacy

/-!
# Continuous Galois and Weil parameters

A representative is a continuous section of the projection of the
L-group. Take the quotient by simultaneous conjugation by elements of
the connected dual. The finite form of a section has prescribed second
coordinate given by restriction to the splitting field.

See Buzzard–Gee §2.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.PointTopology

open TauCeti.SemidirectProduct

namespace TauCeti.LanglandsDual.Presentation

universe u

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation G)
  (R : Type*) [CommRing R] [TopologicalSpace R]

/-- A representative of a Galois parameter. -/
abbrev Parameter := TauCeti.SemidirectProduct.ContinuousSection (D.galoisActionOnPoints R)

/-- A representative over a Weil group with its map to the absolute Galois group. -/
abbrev WeilParameter {W : Type*} [Group W] [TopologicalSpace W]
    (f : W →* Field.absoluteGaloisGroup k) :=
  TauCeti.SemidirectProduct.ContinuousSection (D.weilActionOnPoints R f)

section Projection

variable {Q : Type*} [Group Q] [TopologicalSpace Q]
  {α : Q →* Aut D.dualGroup} {η : Field.absoluteGaloisGroup k →ₜ* Q}
  (h : α.comp η.toMonoidHom = D.coordinateAction)

/-- A parameter is determined by its projection to any level through which
the pinned action factors. Conversely any continuous lift of the specified
quotient homomorphism gives a parameter. -/
def projectAt : D.Parameter R ≃ ContinuousLift (CommHopfAlgCat.pointsAction α R) η :=
  (Equiv.cast (congrArg ContinuousSection (D.galoisActionOnPoints_eq_comp R h))).trans
    (ContinuousSection.project _ η)

theorem projectAt_apply (s : D.Parameter R) (σ : Field.absoluteGaloisGroup k) :
    (D.projectAt R h s).val σ = D.projectTo R h (s.val σ) := by
  apply SemidirectProduct.ext
  · rw [projectAt, Equiv.trans_apply, ContinuousSection.project_left, projectTo_left]
    have aux {b : Field.absoluteGaloisGroup k →* MulAut (D.Points R)}
        (e : D.galoisActionOnPoints R = b) :
        ((Equiv.cast (congrArg ContinuousSection e) s).val σ).left = (s.val σ).left := by
      subst b
      rfl
    exact aux (D.galoisActionOnPoints_eq_comp R h)
  · simp

/-- Projection preserves and reflects conjugacy by the connected factor. -/
@[simp]
theorem classOf_projectAt_eq_iff (s t : D.Parameter R) :
    ContinuousLift.classOf (D.projectAt R h s) = ContinuousLift.classOf (D.projectAt R h t) ↔
      ContinuousLift.classOf s = ContinuousLift.classOf t := by
  rw [projectAt, Equiv.trans_apply, Equiv.trans_apply,
    ContinuousSection.classOf_project (η := η) (β := CommHopfAlgCat.pointsAction α R),
    ContinuousSection.classOf_project (η := η) (β := CommHopfAlgCat.pointsAction α R)]
  have aux {b : Field.absoluteGaloisGroup k →* MulAut (D.Points R)}
      (e : D.galoisActionOnPoints R = b) :
      ContinuousLift.classOf (Equiv.cast (congrArg ContinuousSection e) s) =
        ContinuousLift.classOf (Equiv.cast (congrArg ContinuousSection e) t) ↔
        ContinuousLift.classOf s = ContinuousLift.classOf t := by
    subst b
    rfl
  exact aux (D.galoisActionOnPoints_eq_comp R h)

end Projection

/-- Forgetting the full Galois coordinate at the chosen splitting field. -/
abbrev project : D.Parameter R ≃ ContinuousLift (D.finiteAction R) D.absolute.splittingMap :=
  D.projectAt R (α := D.lift.coordinate) (η := D.absolute.splittingMap) rfl

theorem continuous_orbit (x : D.Points R) :
    Continuous fun σ ↦ D.galoisActionOnPoints R σ x := by
  rw [D.galoisActionOnPoints_factor]
  exact (continuous_of_discreteTopology (f := fun q ↦ D.finiteAction R q x)).comp
    D.absolute.splittingMap.continuous

/-- The pinned action has open kernel in the absolute Galois group. -/
theorem topologicalGroup [IsTopologicalSemiring R] : IsTopologicalGroup (D.LGroup R) :=
  Langlands.LGroup.isTopologicalGroup D.isOpen_ker_coordinateAction R

/-- Galois parameters up to conjugacy by a point of the dual group. -/
abbrev ParameterClasses := ContinuousSection.Classes (D.galoisActionOnPoints R)

/-- Weil parameters up to conjugacy by a point of the dual group. -/
abbrev WeilParameterClasses {W : Type*} [Group W] [TopologicalSpace W]
    (f : W →* Field.absoluteGaloisGroup k) :=
  ContinuousSection.Classes (D.weilActionOnPoints R f)

end TauCeti.LanglandsDual.Presentation
