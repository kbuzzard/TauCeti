/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois
public import TauCeti.RepresentationTheory.Langlands.AlgebraicRealParameter
public import TauCeti.RepresentationTheory.Langlands.Parameter
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.SemidirectProduct
import TauCeti.Algebra.Algebra.Tower

/-!
# Real Weil parameters with prescribed Galois projection

For the Galois form of an L-group, require the image of the generator
of the real Weil group to lie over the chosen conjugation. The image
of the complex subgroup lies in the connected dual by algebraicity.
The pinned action on the integral dual makes conjugation algebraic automatically.
The element of Buzzard–Gee, Lemma 2.3.2, lies over this conjugation too.
-/

public section

noncomputable section

open TauCeti.ClassFieldTheory WeilGroupReal Field TauCeti.Langlands TauCeti.PointTopology

open scoped SemidirectProduct TensorProduct

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance 2000] Ring.toIntAlgebra

universe u

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation G)

/-- Include the complex dual into the Galois form of the L-group. -/
abbrev realIncl :
    WithConv (CommHopfAlgCat.baseChange (K := ℂ) D.dualGroup →ₐ[ℂ] ℂ) →* D.LGroup ℂ :=
  complexDualInclusion (D.galoisActionOnPoints ℂ)

/-- An algebraic parameter with the prescribed projection of the Weil generator. -/
abbrev RealParameter (c : absoluteGaloisGroup k) :=
  {r : AlgebraicRealParameter (D.galoisActionOnPoints ℂ) // (r.weil j).right = c}

/-- The connected inclusion first restricts an algebra map along scalar extension. -/
theorem realIncl_eq_inl (a) : D.realIncl a =
    SemidirectProduct.inl ((TauCeti.AlgHom.baseChangePointsMulEquiv
      (k := ℤ) (K := ℂ) (A := D.dualGroup) (R := ℂ)).symm a) := by
  ext <;> simp [realIncl]

/-- Conjugation by an L-group element preserves the complex dual and is algebraic
on it. The Galois component acts through the pinning. -/
theorem mul_realIncl_mul_inv (g : D.LGroup ℂ)
    (x : WithConv (CommHopfAlgCat.baseChange (K := ℂ) D.dualGroup →ₐ[ℂ] ℂ)) :
    g * D.realIncl x * g⁻¹ =
      D.realIncl (BialgHom.mapDomain
        (CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g).toBialgHom x) := by
  simp only [D.realIncl_eq_inl]
  have h := CommHopfAlgCat.mul_inl_mul_inv_eq_mapDomain D.coordinateAction g x
  simp only [TauCeti.IsScalarTower.toAlgHom_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h
  exact h

variable {D} {c : absoluteGaloisGroup k}

namespace RealParameter

section

variable (w : WeilGroupReal →ₜ* D.LGroup ℂ) (hw : (w j).right = c)
  (f : CommHopfAlgCat.baseChange (K := ℂ) D.dualGroup →ₐc[ℂ]
    LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ)
  (hf : ExtendsRealRestriction f w.toMonoidHom)

/-- A Weil homomorphism with the prescribed projection and an algebraic extension of
its restriction defines a real parameter. Conjugation is algebraic because the action
on the dual comes from automorphisms of its coordinate algebra. -/
def ofWeil : D.RealParameter c :=
  ⟨⟨w, f, hf, ⟨(CommHopfAlgCat.semidirectConjugationBialgEquiv
    D.coordinateAction (w j)).toBialgHom, D.mul_realIncl_mul_inv (w j)⟩⟩, hw⟩

@[simp]
theorem ofWeil_weil : (ofWeil w hw f hf).val.weil = w :=
  (rfl)

@[simp]
theorem ofWeil_torus : (ofWeil w hw f hf).val.torus = f :=
  (rfl)

end

/-- Density of the real points determines the torus morphism, so the Weil
homomorphism alone determines the real parameter. -/
theorem ext {r s : D.RealParameter c} (h : ∀ z, r.val.weil z = s.val.weil z) : r = s :=
  Subtype.ext (AlgebraicRealParameter.weil_injective (ContinuousMonoidHom.ext h))

variable (r : D.RealParameter c)

/-- The two cosets of the complex subgroup project to the identity and the
chosen complex conjugation, respectively. -/
theorem weil_right_cases (z : WeilGroupReal) :
    (WeilGroupReal.toGalois z = 1 ∧ (r.val.weil z).right = 1) ∨
      (WeilGroupReal.toGalois z = Complex.conjAe ∧ (r.val.weil z).right = c) := by
  rcases exists_includeComplex_or_j_mul z with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Or.inl ⟨toGalois_includeComplex u, r.val.weil_includeComplex_right u⟩
  · right
    rw [map_mul WeilGroupReal.toGalois, toGalois_j, toGalois_includeComplex, mul_one,
      map_mul r.val.weil, SemidirectProduct.mul_right, r.property,
      r.val.weil_includeComplex_right, mul_one]
    exact ⟨rfl, rfl⟩

/-- The projection on the whole Weil group is the prescribed localization of
the real Galois quotient. -/
theorem weil_right (d : Gal(ℂ/ℝ) →* absoluteGaloisGroup k) (hd : d Complex.conjAe = c)
    (z : WeilGroupReal) : (r.val.weil z).right = d (WeilGroupReal.toGalois z) := by
  rcases r.weil_right_cases z with ⟨hz, h⟩ | ⟨hz, h⟩
  · rw [hz, map_one, h]
  · rw [hz, hd, h]

local notation "i₀" => Units.mk0 Complex.I Complex.I_ne_zero

private theorem i_sq : i₀ ^ 2 = -1 :=
  Units.ext Complex.I_sq

/-- The Buzzard–Gee involution, using the standard square root of minus one. -/
def alpha : D.LGroup ℂ := r.val.involutionAt i₀

/-- Use the standard complex unit in the algebraic extension of the real parameter. -/
theorem alpha_def : r.alpha = r.val.involutionAt i₀ :=
  (rfl)

@[simp] theorem alpha_sq : r.alpha ^ 2 = 1 :=
  r.val.involutionAt_sq i_sq

@[simp] theorem alpha_right : r.alpha.right = c :=
  (r.val.involutionAt_right i₀).trans r.property

/-- Either square root gives the same class under conjugation by the connected dual. -/
theorem exists_conj_alpha {i : ℂˣ} (hi : i ^ 2 = -1) :
    ∃ g, D.realIncl g * r.val.involutionAt i * (D.realIncl g)⁻¹ = r.alpha :=
  r.val.exists_conj_involutionAt_eq (hi.trans i_sq.symm)

/-- Changing the chosen real localization conjugates the image of the Weil group
and the chosen complex conjugation by the same element of the L-group. -/
def conjugate (g : D.LGroup ℂ) : D.RealParameter (g.right * c * g.right⁻¹) := by
  let : IsTopologicalGroup (D.LGroup ℂ) := D.topologicalGroup ℂ
  let w : WeilGroupReal →ₜ* D.LGroup ℂ :=
    ⟨(MulAut.conj g).toMonoidHom.comp r.val.weil.toMonoidHom,
      (IsTopologicalGroup.continuous_conj g).comp r.val.weil.continuous⟩
  have hw : (w j).right = g.right * c * g.right⁻¹ := by
    change (g * r.val.weil j * g⁻¹).right = _
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      r.property]
  let σ := (CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g).toBialgHom
  exact ofWeil w hw (r.val.torus.comp σ)
    (r.val.extendsWeil.map (MulAut.conj g).toMonoidHom σ (D.mul_realIncl_mul_inv g))

@[simp]
theorem conjugate_weil (g : D.LGroup ℂ) (z : WeilGroupReal) :
    (r.conjugate g).val.weil z = g * r.val.weil z * g⁻¹ := by
  simp only [conjugate, ofWeil_weil, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

/-- On the algebraic extension to the Deligne torus, use the same conjugation
on the complex dual. -/
theorem conjugate_torus (g : D.LGroup ℂ) :
    (r.conjugate g).val.torus =
      r.val.torus.comp
        (CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g).toBialgHom := by
  rw [conjugate, ofWeil_torus]

/-- Conjugate Weil homomorphisms give conjugate involutions even when the
element conjugating them has nontrivial Galois projection. -/
theorem conjugate_alpha {d : absoluteGaloisGroup k} (s : D.RealParameter d) (g : D.LGroup ℂ)
    (h : ∀ w, g * r.val.weil w * g⁻¹ = s.val.weil w) :
    g * r.alpha * g⁻¹ = s.alpha := by
  exact r.val.map_involutionAt s.val (MulAut.conj g).toMonoidHom
    (CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g).toBialgHom
    (D.mul_realIncl_mul_inv g) h i₀

@[simp]
theorem alpha_conjugate (g : D.LGroup ℂ) :
    (r.conjugate g).alpha = g * r.alpha * g⁻¹ :=
  (r.conjugate_alpha _ g (fun z ↦ (r.conjugate_weil g z).symm)).symm

end RealParameter

end TauCeti.LanglandsDual.Presentation
