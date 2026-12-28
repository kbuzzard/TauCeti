/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.RealRestriction
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.RealPoints

/-!
# Conjugation of the two exponents of a real Weil parameter

An algebraic extension of the restriction to the complex numbers is unique
by density of the real points of the Deligne torus. If the Weil generator
acts algebraically on the connected group, it interchanges the two exponents.
This supplies the swap used in Buzzard–Gee, Lemma 2.3.2.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.Cocharacter

variable {R A H : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring H] [_root_.Bialgebra R H]

/-- Precomposing the two-dimensional torus morphism with the exchange of factors. -/
@[simp]
theorem pairPointsHom_comm (f : H →ₐc[R] LaurentPolynomial R ⊗[R] LaurentPolynomial R)
    (x y : Aˣ) :
    pairPointsHom A (((_root_.Bialgebra.TensorProduct.comm R _ _).toBialgHom).comp f) (x, y) =
      pairPointsHom A f (y, x) := by
  apply WithConv.ofConv_injective
  rw [pairPointsHom_apply, pairPointsHom_apply, BialgHom.comp_toAlgHom, ← AlgHom.comp_assoc]
  congr 1
  exact Algebra.TensorProduct.ext' fun a b ↦ mul_comm (laurentEval x b) (laurentEval y a)

/-- Two complex bialgebra maps agree if their points agree on the real Deligne torus. -/
theorem eq_of_pairPointsHom_conj {B : Type*} [Semiring B] [_root_.Bialgebra ℂ B]
    {f g : B →ₐc[ℂ] LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ}
    (h : ∀ z : ℂˣ, pairPointsHom ℂ f (z, star z) = pairPointsHom ℂ g (z, star z)) : f = g := by
  apply BialgHom.coe_toAlgHom_injective
  apply DeligneTorus.algHom_ext_eval_conj
  intro z
  rw [← pairPointsHom_apply, ← pairPointsHom_apply, h z]

end TauCeti.Cocharacter

namespace TauCeti.Langlands.ExtendsRealRestriction

open TauCeti.ClassFieldTheory WeilGroupReal TauCeti.Cocharacter

open scoped SemidirectProduct

variable {k A Γ : Type*} [CommRing k] [Algebra k ℂ] [CommRing A] [HopfAlgebra k A] [Group Γ]
  {μ : Γ →* MulAut (WithConv (A →ₐ[k] ℂ))}
  {f g : ℂ ⊗[k] A →ₐc[ℂ] LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ}
  {r : WeilGroupReal →* WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ}

/-- The restriction to the identity component of the Weil group determines the extension. -/
theorem unique (h : ExtendsRealRestriction f r) (h' : ExtendsRealRestriction g r) : f = g :=
  eq_of_pairPointsHom_conj fun z ↦ complexDualInclusion_injective μ
    ((h.apply_includeComplex z).symm.trans (h'.apply_includeComplex z))

/-- Conjugation by the image of the Weil generator interchanges the two factors. -/
theorem conjugate (h : ExtendsRealRestriction f r) (σ : ℂ ⊗[k] A →ₐc[ℂ] ℂ ⊗[k] A)
    (hj : ∀ a, r j * complexDualInclusion μ a * (r j)⁻¹ =
      complexDualInclusion μ (σ.mapDomain a)) (x y : ℂˣ) :
    r j * complexDualInclusion μ (pairPointsHom ℂ f (x, y)) =
      complexDualInclusion μ (pairPointsHom ℂ f (y, x)) * r j := by
  have he : f.comp σ = ((_root_.Bialgebra.TensorProduct.comm ℂ _ _).toBialgHom).comp f := by
    apply eq_of_pairPointsHom_conj
    intro z
    apply complexDualInclusion_injective μ
    rw [pairPointsHom_comp, pairPointsHom_comm, ← hj,
      ← h.apply_includeComplex z, ← map_inv, ← map_mul,
      ← map_mul, j_mul_includeComplex_mul_inv_j, h.apply_includeComplex (star z), star_star]
  apply mul_inv_eq_iff_eq_mul.mp
  rw [hj, ← pairPointsHom_comp, he, pairPointsHom_comm]

end TauCeti.Langlands.ExtendsRealRestriction
