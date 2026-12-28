/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.RealInvolution
public import TauCeti.RepresentationTheory.Langlands.RealRestrictionConjugation
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation

/-!
# The involution attached to an algebraic real Weil parameter

The restriction to the identity component extends to a morphism from
the complexified Deligne torus.
Conjugation by the image of the other generator acts algebraically on
the connected dual group. These are the hypotheses needed to construct
the involution in Buzzard–Gee, Lemma 2.3.2. The target may be the global
Galois form. Its required projection is then specified separately.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti.ClassFieldTheory WeilGroupReal TauCeti.Cocharacter

namespace TauCeti.Langlands

open scoped SemidirectProduct

variable {k A B Γ Δ : Type*} [CommRing k] [Algebra k ℂ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [Group Γ] [Group Δ]

/-- An algebraic Weil parameter with target a semidirect product by a Galois group.
Relevance and the projection to the Galois group are separate conditions. -/
structure AlgebraicRealParameter (μ : Γ →* MulAut (WithConv (A →ₐ[k] ℂ)))
    [TopologicalSpace (WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ)] where
  /-- The continuous homomorphism of the real Weil group. -/
  weil : WeilGroupReal →ₜ* WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ
  /-- The morphism out of the complexified Deligne torus, on coordinate rings. -/
  torus : ℂ ⊗[k] A →ₐc[ℂ] LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ
  /-- The torus morphism agrees with the Weil homomorphism on real points. -/
  extendsWeil : ExtendsRealRestriction torus weil.toMonoidHom
  /-- Conjugation by the image of the Weil generator acts algebraically. -/
  algebraic : ∃ σ : ℂ ⊗[k] A →ₐc[ℂ] ℂ ⊗[k] A, ∀ a,
    weil j * complexDualInclusion μ a * (weil j)⁻¹ = complexDualInclusion μ (σ.mapDomain a)

namespace AlgebraicRealParameter

variable {μ : Γ →* MulAut (WithConv (A →ₐ[k] ℂ))}
  {ν : Δ →* MulAut (WithConv (B →ₐ[k] ℂ))}
  [TopologicalSpace (WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ)]
  [TopologicalSpace (WithConv (B →ₐ[k] ℂ) ⋊[ν] Δ)] (r : AlgebraicRealParameter μ)

/-- The Weil homomorphism determines the algebraic extension by density. -/
theorem weil_injective :
    Function.Injective (fun r : AlgebraicRealParameter μ ↦ r.weil) := by
  rintro ⟨w, f, hf, ha⟩ ⟨w', f', hf', ha'⟩ (h : w = w')
  subst w'
  obtain rfl := hf.unique hf'
  rfl

local notation "ι" => complexDualInclusion μ
local notation "ι'" => complexDualInclusion ν

/-- The Buzzard–Gee element for a specified unit. It squares to one for either
choice of a square root of minus one. -/
def involutionAt (u : ℂˣ) : WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ :=
  MonoidHom.realInvolution ((ι).comp (pairPointsHom ℂ r.torus)) r.weil.toMonoidHom u

/-- Evaluate the torus morphism on the diagonal and multiply by the image of `j`. -/
theorem involutionAt_def (u : ℂˣ) :
    r.involutionAt u = ι (pairPointsHom ℂ r.torus (u, u)) * r.weil j := by
  rw [involutionAt, MonoidHom.realInvolution_def, MonoidHom.comp_apply]
  exact (rfl)

/-- The image of minus one is the value of the algebraic extension at the diagonal
point, since this point comes from a real point of the Deligne torus. -/
theorem weil_includeComplex_neg_one :
    r.weil (includeComplex (-1)) = ι (pairPointsHom ℂ r.torus (-1, -1)) := by
  have hs : star (-1 : ℂˣ) = -1 := Units.ext (by simp)
  have h := r.extendsWeil.apply_includeComplex (-1)
  rw [hs] at h
  exact h

/-- The square of the image of the real Weil generator. -/
theorem weil_j_sq : r.weil j ^ 2 = ι (pairPointsHom ℂ r.torus (-1, -1)) := by
  rw [← map_pow, j_sq, r.weil_includeComplex_neg_one]

@[simp]
theorem weil_includeComplex_right (z : ℂˣ) : (r.weil (includeComplex z)).right = 1 :=
  (congrArg SemidirectProduct.right (r.extendsWeil.apply_includeComplex z)).trans
    (complexDualInclusion_right _ _)

@[simp]
theorem involutionAt_right (u : ℂˣ) : (r.involutionAt u).right = (r.weil j).right := by
  refine MonoidHom.map_realInvolution_of_comp_eq_one _
    r.weil.toMonoidHom SemidirectProduct.rightHom ?_ u
  exact MonoidHom.ext fun z ↦ complexDualInclusion_right μ (pairPointsHom ℂ r.torus z)

/-- Conjugation by the image of the Weil generator exchanges the two torus factors.
The conjugation relation on real points determines the maps on complex points by density. -/
theorem conjugate_torus (x y : ℂˣ) :
    r.weil j * ι (pairPointsHom ℂ r.torus (x, y)) =
      ι (pairPointsHom ℂ r.torus (y, x)) * r.weil j := by
  obtain ⟨σ, hj⟩ := r.algebraic
  exact r.extendsWeil.conjugate σ hj x y

/-- Either square root of minus one gives an element of order dividing two. -/
theorem involutionAt_sq {u : ℂˣ} (hu : u ^ 2 = -1) : r.involutionAt u ^ 2 = 1 := by
  apply MonoidHom.realInvolution_sq _ _ hu
  · exact r.weil_includeComplex_neg_one
  · exact (r.conjugate_torus u u).symm

/-- Two choices with equal squares give conjugate elements, with conjugator in
the image of the connected group. -/
theorem exists_conj_involutionAt_eq {u v : ℂˣ} (h : u ^ 2 = v ^ 2) :
    ∃ g, ι g * r.involutionAt u * (ι g)⁻¹ = r.involutionAt v := by
  obtain ⟨t, ht⟩ := MonoidHom.exists_mul_realInvolution_eq ((ι).comp (pairPointsHom ℂ r.torus))
    r.weil.toMonoidHom h (r.conjugate_torus (-1) 1)
  exact ⟨pairPointsHom ℂ r.torus t, mul_inv_eq_iff_eq_mul.mpr ht⟩

/-- A subgroup containing the connected dual and the image of j also
contains the Buzzard–Gee element for every unit. -/
theorem involutionAt_mem {S : Subgroup (WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ)}
    (hi : ∀ a, ι a ∈ S) (hj : r.weil j ∈ S) (u : ℂˣ) : r.involutionAt u ∈ S := by
  rw [involutionAt_def]
  exact S.mul_mem (hi (pairPointsHom ℂ r.torus (u, u))) hj

/-- The map on the Galois form of a Levi need only be defined on a subgroup
containing the connected dual and the Weil image. Its effect on the involution
is determined by the Weil homomorphism and algebraicity on the connected part. -/
theorem map_involutionAt_subgroup (s : AlgebraicRealParameter ν)
    {S : Subgroup (WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ)}
    (hi : ∀ a, ι a ∈ S) (hw : ∀ w, r.weil w ∈ S)
    (F : S →* WithConv (B →ₐ[k] ℂ) ⋊[ν] Δ) (τ : ℂ ⊗[k] B →ₐc[ℂ] ℂ ⊗[k] A)
    (hF : ∀ a, F ⟨ι a, hi a⟩ = ι' (τ.mapDomain a))
    (hr : ∀ w, F ⟨r.weil w, hw w⟩ = s.weil w) (u : ℂˣ) :
    F ⟨r.involutionAt u, r.involutionAt_mem hi (hw j) u⟩ = s.involutionAt u := by
  have he : r.torus.comp τ = s.torus := by
    apply eq_of_pairPointsHom_conj
    intro z
    apply complexDualInclusion_injective ν
    rw [pairPointsHom_comp, ← hF, ← s.extendsWeil.apply_includeComplex z]
    refine (congrArg F (Subtype.ext ?_)).trans (hr (includeComplex z))
    exact (r.extendsWeil.apply_includeComplex z).symm
  have hmul : (⟨r.involutionAt u, r.involutionAt_mem hi (hw j) u⟩ : S) =
      ⟨ι (pairPointsHom ℂ r.torus (u, u)), hi _⟩ * ⟨r.weil j, hw j⟩ := by
    apply Subtype.ext
    exact r.involutionAt_def u
  rw [hmul, map_mul, hF, hr, ← pairPointsHom_comp, he, s.involutionAt_def]

/-- Functoriality under a homomorphism inducing an algebraic map on the connected
groups. No compatibility of the torus morphisms needs to be assumed. -/
theorem map_involutionAt (s : AlgebraicRealParameter ν)
    (F : WithConv (A →ₐ[k] ℂ) ⋊[μ] Γ →* WithConv (B →ₐ[k] ℂ) ⋊[ν] Δ)
    (τ : ℂ ⊗[k] B →ₐc[ℂ] ℂ ⊗[k] A) (hF : ∀ a, F (ι a) = ι' (τ.mapDomain a))
    (hw : ∀ w, F (r.weil w) = s.weil w) (u : ℂˣ) :
    F (r.involutionAt u) = s.involutionAt u := by
  exact r.map_involutionAt_subgroup s (S := ⊤) (fun _ ↦ trivial) (fun _ ↦ trivial)
    (F.comp (⊤ : Subgroup _).subtype) τ hF hw u

/-- Conjugating the Weil parameter also conjugates the associated involution. -/
theorem conjugate_involutionAt (s : AlgebraicRealParameter μ)
    (g : WithConv (ℂ ⊗[k] A →ₐ[ℂ] ℂ))
    (hg : ∀ w, ι g * r.weil w * (ι g)⁻¹ = s.weil w) (u : ℂˣ) :
    ι g * r.involutionAt u * (ι g)⁻¹ = s.involutionAt u := by
  apply r.map_involutionAt s (MulAut.conj (ι g)).toMonoidHom
    (TauCeti.HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom _ hg
  intro x
  rw [BialgHom.mapDomain_apply, TauCeti.HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
    TauCeti.HopfAlgebra.comp_pointConjugationAlgHom_self, map_mul, map_mul, map_inv]
  rfl

end AlgebraicRealParameter

end TauCeti.Langlands
