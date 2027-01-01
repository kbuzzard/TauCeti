/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.DualGroup
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients

/-!
# The Galois and Weil forms of the L-group of a reductive group

Apply the L-group construction to the pinned integral dual. The Galois
form projects to any level through which the action on the coordinate
ring factors. This includes the Galois group of the specified splitting
field. The projection commutes with arbitrary changes of coefficients.

A finite level here uses the abstract semidirect product. We compare
the projection with the map to points of the affine group at finite level using
`ConstantGroup.semidirectPoint`. Over disconnected rings the latter
point group can be larger.

See Buzzard–Gee §2.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.LanglandsDual.Presentation

universe u

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation G)
  (R : Type*) [CommRing R]

/-- The L-group with its absolute Galois coordinate. -/
abbrev LGroup := Langlands.LGroup D.coordinateAction R

/-- The Weil form at a given map to the absolute Galois group. -/
abbrev WeilLGroup {W : Type*} [Group W] (f : W →* Field.absoluteGaloisGroup k) :=
  Langlands.LGroup (D.coordinateAction.comp f) R

/-- The finite Galois form for the specified splitting field. -/
abbrev FiniteLGroup := Langlands.LGroup D.lift.coordinate R

section Projection

variable {Q : Type*} [Group Q] {η : Field.absoluteGaloisGroup k →* Q}
  {α : Q →* Aut D.dualGroup} (h : α.comp η = D.coordinateAction)

/-- Project the L-group to a level through which the pinned action factors. -/
def projectTo : D.LGroup R →* Langlands.LGroup α R :=
  Langlands.LGroup.map (𝟙 D.dualGroup) η (fun w ↦ by simp [← h]) R

@[simp]
theorem projectTo_left (x : D.LGroup R) : (D.projectTo R h x).left = x.left := by
  rw [projectTo, Langlands.LGroup.map_left]
  change BialgHom.mapDomain (BialgHom.id ℤ D.dualGroup) x.left = x.left
  rw [BialgHom.mapDomain_id, MonoidHom.id_apply]

@[simp]
theorem projectTo_right (x : D.LGroup R) :
    (D.projectTo R h x).right = η x.right := by
  rw [projectTo, Langlands.LGroup.map_right]

theorem projectTo_surjective (hη : Function.Surjective η) :
    Function.Surjective (D.projectTo R h) := by
  intro z
  obtain ⟨σ, hσ⟩ := hη z.right
  exact ⟨⟨z.left, σ⟩, SemidirectProduct.ext (D.projectTo_left R h _)
    ((D.projectTo_right R h _).trans hσ)⟩

variable {R}

/-- The projection to a Galois level is compatible with change of coefficients. -/
theorem projectTo_mapValue {S : Type*} [CommRing S] (f : R →+* S) (x : D.LGroup R) :
    D.projectTo S h (Langlands.LGroup.mapValue D.coordinateAction f.toIntAlgHom x) =
      Langlands.LGroup.mapValue α f.toIntAlgHom (D.projectTo R h x) := by
  unfold projectTo
  exact (Langlands.LGroup.mapValue_map _ _ _ _ _).symm

end Projection

/-- The projection to the finite Galois form specified in the presentation. -/
abbrev toFiniteLGroup : D.LGroup R →* D.FiniteLGroup R :=
  D.projectTo R (η := D.absolute.splittingMap.toMonoidHom) (α := D.lift.coordinate) rfl

theorem toFiniteLGroup_surjective : Function.Surjective (D.toFiniteLGroup R) :=
  D.projectTo_surjective R _
    D.absolute.splittingField.toIntermediateField.val.restrictNormalContinuousMonoidHom_surjective

/-- Passing to the group scheme at finite level gives the same point as first projecting
to the abstract finite form, even for a disconnected coefficient ring. -/
theorem semidirectPoint_projectTo {Q : Type} [Group Q] [Finite Q]
    {η : Field.absoluteGaloisGroup k →* Q} {α : Q →* Aut D.dualGroup}
    (h : α.comp η = D.coordinateAction) {A : Type} [CommRing A] (x : D.LGroup A) :
    ConstantGroup.semidirectPoint α A (D.projectTo A h x) =
      Langlands.LGroup.toFiniteForm h x := by
  rw [Langlands.LGroup.toFiniteForm_apply]
  exact congrArg _ (SemidirectProduct.ext (D.projectTo_left A h x) (D.projectTo_right A h x))

end TauCeti.LanglandsDual.Presentation
