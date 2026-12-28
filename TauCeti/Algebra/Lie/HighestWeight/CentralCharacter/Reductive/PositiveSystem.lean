/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Infinitesimal
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.ChangeBase

/-!
# Infinitesimal weights independent of the positive system

For an ordinary infinitesimal weight it suffices to test any one positive system.
The Weyl vector in the associated Verma parameter changes with that system.
-/

public section

namespace TauCeti

open LieAlgebra

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] [HasCentralRadical k L]
  {H : LieSubalgebra k (derivedSeries k L 1)} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable k H (derivedSeries k L 1)]
  (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  (ζ : Module.Dual k (center k L)) (μ : Module.Dual k H)

variable {M ζ μ} in
/-- The same ordinary infinitesimal weight works for any choice of positive roots.
The Verma parameter changes from `μ - ρ_b` to `μ - ρ_b'`. -/
theorem HasInfinitesimalWeight.changeBase {b : (IsKilling.rootSystem H).Base}
    (h : HasInfinitesimalWeight b M ζ μ) (b' : (IsKilling.rootSystem H).Base) :
    HasInfinitesimalWeight b' M ζ μ := by
  rwa [hasInfinitesimalWeight_iff, reductiveCentralCharacter_sub_weylVector_eq b' b,
    ← hasInfinitesimalWeight_iff]

/-- It suffices to test one prescribed positive system. -/
theorem forall_hasInfinitesimalWeight_iff (b : (IsKilling.rootSystem H).Base) :
    (∀ b', HasInfinitesimalWeight b' M ζ μ) ↔ HasInfinitesimalWeight b M ζ μ :=
  ⟨fun h ↦ h b, fun h ↦ h.changeBase⟩

/-- The condition on all positive systems always includes an actual test,
also for an abelian Lie algebra. -/
theorem forall_hasInfinitesimalWeight_iff_exists :
    (∀ b, HasInfinitesimalWeight b M ζ μ) ↔ ∃ b, HasInfinitesimalWeight b M ζ μ := by
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  exact ⟨fun h ↦ ⟨b, h b⟩, fun ⟨_, h⟩ ↦ h.changeBase⟩

end TauCeti
