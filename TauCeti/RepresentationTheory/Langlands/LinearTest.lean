/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Lift
public import TauCeti.RepresentationTheory.Langlands.Parameter
public import TauCeti.RepresentationTheory.Continuous.FiniteModel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Faithful tests of a Galois parameter

Compose a continuous section with the projection to the finite form of the L-group and a
closed immersion of that form over the rationals. The composite still determines the entire
section. Over the algebraic closure of the p-adic numbers its entries lie in a single finite
extension, which may also contain a prescribed finite coefficient field.

A closed immersion over the rationals is defined over every coefficient field used
by the test.
-/

public section

noncomputable section

open TauCeti.PointTopology
open scoped MatrixGroups

namespace TauCeti.LanglandsDual.Presentation

universe v w z

variable {k : Type} [Field k] {G : ReductiveCommHopfAlgCat.{0} k}
  (D : Presentation.{0, v, w, z} G)

/-- A closed immersion over ℚ of the finite form fixed by the presentation. -/
abbrev Test := ConstantGroup.LinearTest D.lift.coordinate ℚ

variable (s : D.Test)

section Linear

variable {R : Type} [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
  [ContinuousAdd R] [ContinuousConstSMul ℚ R]

/-- The projection to the finite form followed by the chosen matrix representation. -/
def linear (ρ : D.Parameter R) : Field.absoluteGaloisGroup k →ₜ* GL (Fin s.dim) R :=
  s.onLift (D.project R ρ)

theorem linear_apply (ρ : D.Parameter R) (g : Field.absoluteGaloisGroup k) :
    D.linear s ρ g = s.realize R ((D.project R ρ).val g) :=
  s.onLift_apply _ _

/-- The forgotten Galois coordinate is recovered from the section condition. -/
theorem linear_injective : Function.Injective (D.linear (R := R) s) :=
  s.onLift_injective.comp (D.project R).injective

/-- Conjugacy of sections can be checked in any one faithful test. The change of
basis must belong to the image of the connected dual group. -/
theorem classOf_eq_iff_linear (ρ σ : D.Parameter R) :
    SemidirectProduct.ContinuousLift.classOf ρ = SemidirectProduct.ContinuousLift.classOf σ ↔
      ∃ x : D.Points R, ∀ g,
        s.realize R (_root_.SemidirectProduct.inl x) * D.linear s ρ g =
          D.linear s σ g * s.realize R (_root_.SemidirectProduct.inl x) := by
  rw [← D.classOf_projectAt_eq_iff R
    (η := D.absolute.splittingMap) (α := D.lift.coordinate) rfl ρ σ]
  exact s.classOf_eq_iff_onLift (D.project R ρ) (D.project R σ)

end Linear

variable (p : ℕ) [Fact p.Prime] (ρ : D.Parameter (PadicAlgCl p))

/-- A finite coefficient model in the basis of the chosen rational test. -/
abbrev Model :=
  CoefficientDescent.FiniteModel ℚ_[p] (D.linear s ρ).toMonoidHom

/-- The model may include any prescribed finite extension, for instance the compositum of
the images of the local field under all coefficient labels. -/
theorem exists_model_over (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] E] : ∃ M : D.Model s p ρ, E ≤ M.field := by
  obtain ⟨M, hM⟩ := CoefficientDescent.FiniteModel.exists_field_eq_sup_entryField_padicAlgCl p
    (r := (D.linear s ρ).toMonoidHom) (D.linear s ρ).continuous E
  exact ⟨M, by rw [hM]; exact le_sup_left⟩

end TauCeti.LanglandsDual.Presentation
