/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map

/-!
# The character and cocharacter pairing on tangent spaces

A character differential takes the image of a Laurent tangent vector with
coordinate `v` to the integral pairing times `v`.
-/

public section

namespace TauCeti.DiagonalizableGroup

open TauCeti.Bialgebra

variable {R B : Type*}

section

variable {X : Type*} [CommMonoid X]

local notation "A" => MonoidAlgebra R X

variable (R B) in
/-- Pairing a character differential with a cocharacter differential gives the integral
pairing times the coordinate of the Laurent tangent vector. -/
@[simp↓]
theorem characterToTangentDual_cocharacter [CommSemiring R] [Ring B] [Algebra R B]
    (m : Additive X) (ψ : X →* Multiplicative ℤ) (v : B) :
    characterToTangentDual R B m (derivationComp
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm v)) =
        (ψ m.toMul).toAdd • v := by
  rw [characterToTangentDual_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    BialgHom.cocharacter_id_single, ← LaurentPolynomial.T,
    MultiplicativeGroup.tangentLinearEquiv_symm_apply_T]

variable (R B) in
/-- Pairing a character differential with the image of the Laurent tangent vector
under the Lie algebra homomorphism of a cocharacter gives the integral pairing
times its coordinate. -/
-- Apply before the simplifier expands the character differential.
@[simp↓]
theorem characterToTangentDual_derivationCompLieHom_cocharacter
    [CommRing R] [CommRing B] [Algebra R B]
    (m : Additive X) (ψ : X →* Multiplicative ℤ) (v : B) :
    characterToTangentDual R B m (derivationCompLieHom
      ((BialgHom.id R A).cocharacter ψ)
      ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm v)) =
        (ψ m.toMul).toAdd • v := by
  rw [derivationCompLieHom_apply, characterToTangentDual_cocharacter]

end

end TauCeti.DiagonalizableGroup
