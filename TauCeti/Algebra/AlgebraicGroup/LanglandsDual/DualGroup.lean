/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Geometric
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.PinnedAction
public import TauCeti.FieldTheory.Galois.Restriction

/-!
# The Galois action on a pinned Langlands dual

A presentation for a connected reductive group supplies the integral
dual with the based identification and pinned lift. Its two root models
describe actual maximal tori, roots and Weyl actions. The action on dual
cocharacters is the original action on characters.
The Galois action on the coordinate ring is defined over ℤ.
On points with values in a coefficient ring the action fixes the coefficients.

See Buzzard–Gee §2.1.
-/

public section

noncomputable section

namespace TauCeti.LanglandsDual

universe u v w z

variable {k : Type u} [Field k]

/-- The projection from the absolute Galois group to the group acting on the
based root datum. Giving the source as the absolute Galois group permits composition
with a parameter without unfolding the definition of the absolute Galois group. -/
abbrev AbsoluteRootData.splittingMap {G : ReductiveCommHopfAlgCat.{u} k}
    (A : AbsoluteRootData.{u, v, w, z} G) :
    Field.absoluteGaloisGroup k →ₜ* Gal(A.splittingField/k) :=
  A.splittingField.toIntermediateField.val.restrictNormalContinuousMonoidHom

/-- An absolute root datum for G and a pinned split integral dual realizing
its flip. The action on the dual is a lift through pinning-preserving
automorphisms of the finite Galois action of the absolute datum. -/
structure Presentation (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- The absolute based root datum and its realization for the original group. -/
  absolute : AbsoluteRootData.{u, v, w, z} G
  /-- The integral coordinate algebra of the split connected dual group. -/
  dualGroup : _root_.CommHopfAlgCat.{0} ℤ
  /-- Smoothness over ℤ, also giving finite presentation. -/
  [smooth : Algebra.Smooth ℤ dualGroup]
  /-- The pinning of the split integral model. -/
  pinning : Pinning ℤ dualGroup absolute.rank
  /-- The realization of the flipped based root datum on the pinned dual torus. -/
  model : pinning.torus.RootModel pinning.borel absolute.base.flip
  /-- The action preserving the pinning and inducing the prescribed dual Galois action. -/
  lift : model.PinnedAction (absolute.base.dualGaloisAction absolute.splittingAction)

namespace Presentation

attribute [instance] smooth

variable {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation.{u, v, w, z} G)
  (R : Type*) [CommRing R]

/-- Points of the connected dual in the given coefficient ring. -/
abbrev Points := WithConv (D.dualGroup →ₐ[ℤ] R)

/-- The action on the integral coordinate algebra of the Langlands dual. -/
abbrev coordinateAction : Field.absoluteGaloisGroup k →* CategoryTheory.Aut D.dualGroup :=
  D.lift.coordinate.comp D.absolute.splittingMap.toMonoidHom

theorem finite_range_coordinateAction : Set.Finite (Set.range D.coordinateAction) :=
  (Set.finite_range D.lift.coordinate).subset
    (Set.range_comp_subset_range D.absolute.splittingMap D.lift.coordinate)

theorem isOpen_ker_coordinateAction :
    IsOpen (D.coordinateAction.ker : Set (Field.absoluteGaloisGroup k)) :=
  (isOpen_discrete (D.lift.coordinate.ker : Set Gal(D.absolute.splittingField/k))).preimage
    D.absolute.splittingMap.continuous

/-- The finite Galois group acts through pinned automorphisms. -/
abbrev finiteAction : Gal(D.absolute.splittingField/k) →* MulAut (D.Points R) :=
  CommHopfAlgCat.pointsAction D.lift.coordinate R

/-- The pinned Galois action, through restriction to the finite splitting field. -/
abbrev galoisActionOnPoints : Field.absoluteGaloisGroup k →* MulAut (D.Points R) :=
  CommHopfAlgCat.pointsAction D.coordinateAction R

/-- Every factorization of the action on the coordinate ring induces a
factorization of the action on points. -/
theorem galoisActionOnPoints_eq_comp {Q : Type*} [Monoid Q]
    {α : Q →* CategoryTheory.Aut D.dualGroup} {η : Field.absoluteGaloisGroup k →* Q}
    (h : α.comp η = D.coordinateAction) :
    D.galoisActionOnPoints R = (CommHopfAlgCat.pointsAction α R).comp η := by
  rw [← CommHopfAlgCat.pointsAction_comp, h]

/-- The prescribed factorization at the chosen splitting field. -/
theorem galoisActionOnPoints_factor :
    D.galoisActionOnPoints R = (D.finiteAction R).comp D.absolute.splittingMap.toMonoidHom :=
  CommHopfAlgCat.pointsAction_comp _ _ _

/-- Pull back the pinned action to a Weil group. -/
abbrev weilActionOnPoints {W : Type*} [Monoid W] (f : W →* Field.absoluteGaloisGroup k) :
    W →* MulAut (D.Points R) :=
  CommHopfAlgCat.pointsAction (D.coordinateAction.comp f) R

theorem weilActionOnPoints_eq_comp {W : Type*} [Monoid W]
    (f : W →* Field.absoluteGaloisGroup k) :
    D.weilActionOnPoints R f = (D.galoisActionOnPoints R).comp f :=
  CommHopfAlgCat.pointsAction_comp _ _ _

theorem finite_range_galoisActionOnPoints : Set.Finite (Set.range (D.galoisActionOnPoints R)) :=
  CommHopfAlgCat.finite_range_pointsAction D.finite_range_coordinateAction R

theorem isOpen_ker_galoisActionOnPoints :
    IsOpen ((D.galoisActionOnPoints R).ker : Set (Field.absoluteGaloisGroup k)) :=
  Subgroup.isOpen_mono (H₁ := D.coordinateAction.ker)
    (CommHopfAlgCat.ker_le_ker_pointsAction D.coordinateAction R)
    D.isOpen_ker_coordinateAction

-- Keep the source of restriction in the absolute Galois group when composing actions.
private theorem basedAction_factor :
    D.absolute.galoisAction =
      D.absolute.splittingAction.comp D.absolute.splittingMap.toMonoidHom := by
  refine MonoidHom.ext fun σ ↦ ?_
  refine (DFunLike.congr_fun D.absolute.galoisAction_def σ).trans ?_
  exact congrArg D.absolute.splittingAction
    (IntermediateField.restrictNormalContinuousMonoidHom_val_apply
      D.absolute.splittingField.toIntermediateField σ).symm

/-- The action on the dual torus is contragredient to that on the original
cocharacter lattice. The values in the unit group are fixed. -/
theorem galoisActionOnPoints_torus {S : Type*} [CommRing S]
    (σ : Field.absoluteGaloisGroup k) (t : Multiplicative D.absolute.cocharacter →* Sˣ) :
    D.galoisActionOnPoints S σ (D.model.torusPoints t) =
      D.model.torusPoints
        ((D.absolute.pairing.flip.weightRepresentation (D.absolute.base.flip.basedAut.subtype.comp
          D.absolute.dualGaloisAction)).toMulAut.dualAction
          Sˣ σ t) := by
  rw [galoisActionOnPoints_factor, MonoidHom.comp_apply, finiteAction,
    D.lift.pointsAction_torusPoints]
  apply congrArg
  refine MonoidHom.ext fun y ↦ ?_
  simp [D.absolute.dualGaloisAction_def, D.basedAction_factor,
    RootPairing.Base.dualGaloisAction_comp]

/-- Under duality it is the action on the original characters that acts
on cocharacters of the dual torus. -/
theorem galoisActionOnPoints_cocharacter {S : Type*} [CommRing S]
    (σ : Field.absoluteGaloisGroup k) (x : D.absolute.character) (u : Sˣ) :
    D.galoisActionOnPoints S σ (D.model.cocharacterPoints x u) =
      D.model.cocharacterPoints (D.absolute.pairing.weightRepresentation
        (D.absolute.base.basedAut.subtype.comp D.absolute.galoisAction) σ x) u := by
  rw [galoisActionOnPoints_factor, D.basedAction_factor, ← MonoidHom.comp_assoc,
    RootPairing.weightRepresentation_comp]
  exact D.lift.pointsAction_cocharacterPoints (D.absolute.splittingMap σ) x u

end Presentation

end TauCeti.LanglandsDual
