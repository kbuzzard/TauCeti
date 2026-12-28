/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.RealParameter
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Relative
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.Group.Center
import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Factorization of a real Weil parameter through a Levi

In the local Galois form, take the pointwise centralizer of a maximal
algebraic torus centralizing the parameter, as in Adams–Vogan (6.12).
Both the Weil homomorphism and the involution of Buzzard–Gee, Lemma 2.3.2,
factor through this Levi. For a discrete parameter the Levi is the full
local Galois form.
-/

public section

noncomputable section

open TauCeti.PointTopology TauCeti.ClassFieldTheory WeilGroupReal Field
open scoped SemidirectProduct

namespace TauCeti.LanglandsDual.Presentation

attribute [local instance 2000] Ring.toIntAlgebra

universe u

variable {k : Type u} [Field k] {G : ReductiveCommHopfAlgCat.{u} k} (D : Presentation G)

/-- Coordinate algebra of the complex dual group. -/
abbrev complexDual : FiniteTypeCommHopfAlgCat.{0, 0} ℂ :=
  FiniteTypeCommHopfAlgCat.of ℂ (CommHopfAlgCat.baseChange (K := ℂ) D.dualGroup)

/-- The local Galois form inside the global one. -/
def realForm (c : absoluteGaloisGroup k) : Subgroup (D.LGroup ℂ) :=
  (Subgroup.zpowers c).comap SemidirectProduct.rightHom

theorem mem_realForm_iff (c : absoluteGaloisGroup k) (x : D.LGroup ℂ) :
    x ∈ D.realForm c ↔ x.right ∈ Subgroup.zpowers c :=
  Iff.rfl

theorem realIncl_mem_realForm (c : absoluteGaloisGroup k) (a) :
    D.realIncl a ∈ D.realForm c := by
  rw [D.mem_realForm_iff, D.realIncl_eq_inl, SemidirectProduct.right_inl]
  exact (Subgroup.zpowers c).one_mem

/-- The centralizer in the Galois form of the complex points of a closed subgroup. -/
def dualCentralizer (I : HopfIdeal ℂ D.complexDual) : Subgroup (D.LGroup ℂ) :=
  Subgroup.centralizer (D.realIncl '' ↑(CommHopfAlgCat.quotientPointsSubgroup
    D.complexDual.obj I (CommAlgCat.of ℂ ℂ)))

/-- Centralize the subgroup inside the local Galois form. -/
def realLevi (c : absoluteGaloisGroup k) (I : HopfIdeal ℂ D.complexDual) :
    Subgroup (D.LGroup ℂ) :=
  D.realForm c ⊓ D.dualCentralizer I

variable (I : HopfIdeal ℂ D.complexDual)

/-- Transport the local subgroup along a change of the chosen complex conjugation. -/
theorem mem_realForm_conj_iff {c d : absoluteGaloisGroup k} (g : D.LGroup ℂ)
    (hd : g.right * c * g.right⁻¹ = d) (y : D.LGroup ℂ) :
    g * y * g⁻¹ ∈ D.realForm d ↔ y ∈ D.realForm c := by
  let f := (MulAut.conj g.right).toMonoidHom
  have h : f c = d := hd
  rw [D.mem_realForm_iff, D.mem_realForm_iff, SemidirectProduct.mul_right,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right, ← h, ← f.map_zpowers]
  exact Subgroup.mem_map_iff_mem (f := f) (MulAut.conj g.right).injective

/-- An automorphism of the complex dual induced by an element of the
L-group transports centralizers, including their nonidentity components. -/
theorem mem_dualCentralizer_comap_iff (g : D.LGroup ℂ)
    (e : D.complexDual ≃ₐc[ℂ] D.complexDual)
    (he : ∀ x, g * D.realIncl x * g⁻¹ = D.realIncl (e.toBialgHom.mapDomain x))
    (y : D.LGroup ℂ) :
    g * y * g⁻¹ ∈ D.dualCentralizer (I.comapOfSurjective e.toBialgHom e.surjective) ↔
      y ∈ D.dualCentralizer I := by
  have hf : D.realIncl ∘ e.toBialgHom.mapDomain = MulAut.conj g ∘ D.realIncl :=
    funext fun x ↦ (he x).symm
  change _ ∈ (D.realIncl '' ↑(CommHopfAlgCat.quotientPointsSubgroup D.complexDual.obj
    _ (CommAlgCat.of ℂ ℂ))).centralizer ↔ _ ∈ (D.realIncl '' ↑(CommHopfAlgCat.quotientPointsSubgroup
      D.complexDual.obj I (CommAlgCat.of ℂ ℂ))).centralizer
  -- The ideal is in the original bundled algebra, whose carrier is rebundled in the lemma.
  erw [BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map e.toBialgHom e.surjective]
  rw [Subgroup.coe_map, ← Set.image_comp, hf, Set.image_comp, Set.centralizer_image,
    ← MulAut.conj_apply]
  exact (MulAut.conj g).injective.mem_set_image

variable {D} {c : absoluteGaloisGroup k}

namespace RealParameter

variable (r : D.RealParameter c) {I : HopfIdeal ℂ D.complexDual}

/-- Maximality among the algebraic tori centralizing the Weil image. -/
def IsMaximalCentralizingTorus (I : HopfIdeal ℂ D.complexDual) : Prop :=
  HopfIdeal.IsMaximalTorusIn D.complexDual
    (D.realIncl ⁻¹' (Set.range r.val.weil).centralizer) I

theorem isMaximalCentralizingTorus_iff :
    r.IsMaximalCentralizingTorus I ↔ Minimal (fun J : HopfIdeal ℂ D.complexDual ↦
      torusCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.quotient D.complexDual J) ∧
      Set.range r.val.weil ⊆ ↑(D.dualCentralizer J)) I :=
  HopfIdeal.isMaximalTorusIn_preimage_centralizer_iff (H := D.complexDual) (I := I)
    D.realIncl (Set.range r.val.weil)

/-- A discrete parameter is contained in no proper L-Levi. Every algebraic
torus commuting with it must commute with the whole connected dual. -/
def IsDiscrete : Prop :=
  ∀ J : HopfIdeal ℂ D.complexDual,
    torusCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.quotient D.complexDual J) →
    Set.range r.val.weil ⊆ ↑(D.dualCentralizer J) →
    ∀ y : D.Points ℂ, SemidirectProduct.inl y ∈ D.dualCentralizer J

theorem isDiscrete_iff_forall_inl_mem :
    r.IsDiscrete ↔
      ∀ J : HopfIdeal ℂ D.complexDual,
        torusCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.quotient D.complexDual J) →
        Set.range r.val.weil ⊆ ↑(D.dualCentralizer J) →
        ∀ y : D.Points ℂ, SemidirectProduct.inl y ∈ D.dualCentralizer J :=
  Iff.rfl

theorem right_mem (w : WeilGroupReal) : (r.val.weil w).right ∈ Subgroup.zpowers c := by
  rcases r.weil_right_cases w with ⟨_, he⟩ | ⟨_, he⟩
  · rw [he]
    exact Subgroup.one_mem _
  · rw [he]
    exact Subgroup.mem_zpowers _

theorem alpha_mem_realForm : r.alpha ∈ D.realForm c := by
  rw [D.mem_realForm_iff, r.alpha_right]
  exact Subgroup.mem_zpowers _

variable {r}

theorem IsMaximalCentralizingTorus.weil_mem (h : r.IsMaximalCentralizingTorus I)
    (w : WeilGroupReal) : r.val.weil w ∈ D.dualCentralizer I :=
  (r.isMaximalCentralizingTorus_iff.mp h).1.2 (Set.mem_range_self w)

theorem weil_mem_realLevi (h : r.IsMaximalCentralizingTorus I) (w : WeilGroupReal) :
    r.val.weil w ∈ D.realLevi c I :=
  ⟨r.right_mem w, h.weil_mem w⟩

theorem alpha_mem_realLevi (h : r.IsMaximalCentralizingTorus I) :
    r.alpha ∈ D.realLevi c I := by
  constructor
  · exact r.alpha_mem_realForm
  · refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    apply mul_inv_eq_iff_eq_mul.mp
    apply r.conjugate_alpha r (D.realIncl t)
    intro w
    rw [mul_inv_eq_iff_eq_mul]
    exact Subgroup.mem_centralizer_iff.mp (h.weil_mem w) _ (Set.mem_image_of_mem D.realIncl ht)

/-- The entire Weil parameter as a continuous homomorphism into the local Levi. -/
def toRealLevi (h : r.IsMaximalCentralizingTorus I) :
    WeilGroupReal →ₜ* D.realLevi c I where
  toFun w := ⟨r.val.weil w, weil_mem_realLevi h w⟩
  map_one' := Subtype.ext (map_one r.val.weil)
  map_mul' u v := Subtype.ext (map_mul r.val.weil u v)
  continuous_toFun := r.val.weil.continuous.subtype_mk _

@[simp] theorem toRealLevi_apply (h : r.IsMaximalCentralizingTorus I) (w : WeilGroupReal) :
    (toRealLevi h w : D.LGroup ℂ) = r.val.weil w := (rfl)

/-- Projection of the local Levi to the real Galois group. -/
def projection (c : absoluteGaloisGroup k) (I : HopfIdeal ℂ D.complexDual) :
    D.realLevi c I →* Subgroup.zpowers c :=
  (SemidirectProduct.rightHom.comp (D.realLevi c I).subtype).codRestrict
    (Subgroup.zpowers c) (fun x ↦ x.property.1)

/-- The image of the Weil parameter already projects onto the entire local Galois group. -/
theorem projection_surjective (h : r.IsMaximalCentralizingTorus I) :
    Function.Surjective ((projection c I).comp (toRealLevi h).toMonoidHom) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  refine ⟨j ^ n, Subtype.ext ?_⟩
  rw [map_zpow, Subgroup.coe_zpow]
  exact congrArg (fun g ↦ g ^ n) r.property

/-- The involution in the Levi itself, whose image in the ambient group is α. -/
def leviAlpha (h : r.IsMaximalCentralizingTorus I) : D.realLevi c I :=
  ⟨r.alpha, alpha_mem_realLevi h⟩

@[simp]
theorem coe_leviAlpha (h : r.IsMaximalCentralizingTorus I) :
    (leviAlpha h : D.LGroup ℂ) = r.alpha := by
  rw [leviAlpha]

theorem leviAlpha_sq (h : r.IsMaximalCentralizingTorus I) : leviAlpha h ^ 2 = 1 := by
  ext1
  rw [Subgroup.coe_pow]
  exact r.alpha_sq

theorem projection_leviAlpha (h : r.IsMaximalCentralizingTorus I) :
    (projection c I (leviAlpha h) : absoluteGaloisGroup k) = c := r.alpha_right

/-- A subgroup commuting with the image of j centralizes the whole local form
exactly when it centralizes the connected dual. -/
theorem realLevi_eq_iff (hj : r.val.weil j ∈ D.dualCentralizer I) :
    D.realLevi c I = D.realForm c ↔
      ∀ y : D.Points ℂ, SemidirectProduct.inl y ∈ D.dualCentralizer I := by
  constructor
  · intro h y
    apply (show D.realForm c ≤ D.dualCentralizer I from inf_eq_left.mp h)
    rw [D.mem_realForm_iff, SemidirectProduct.right_inl]
    exact Subgroup.one_mem _
  intro hd
  apply inf_eq_left.mpr
  intro x hx
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (show x.right ∈ Subgroup.zpowers c from hx)
  have hu : x * (r.val.weil j ^ n)⁻¹ ∈ SemidirectProduct.rightHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
    change x.right * ((r.val.weil j).right ^ n)⁻¹ = 1
    rw [r.property, hn, mul_inv_cancel]
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hu
  obtain ⟨g, hg⟩ := hu
  have hh := (D.dualCentralizer I).mul_mem (hd g) ((D.dualCentralizer I).zpow_mem hj n)
  rwa [hg, inv_mul_cancel_right] at hh

/-- Discreteness means that every algebraic torus commuting with the Weil image
has the full local group as its centralizer in the local form. -/
theorem isDiscrete_iff : r.IsDiscrete ↔ ∀ J : HopfIdeal ℂ D.complexDual,
    torusCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.quotient D.complexDual J) →
    Set.range r.val.weil ⊆ ↑(D.dualCentralizer J) → D.realLevi c J = D.realForm c := by
  unfold IsDiscrete
  exact forall_congr' fun J ↦ forall_congr' fun _ ↦ forall_congr' fun hj ↦
    (realLevi_eq_iff (r := r) (I := J) (hj (Set.mem_range_self j))).symm

/-- For a discrete parameter the Levi cut out by any maximal centralizing
torus is the whole local form. -/
theorem IsDiscrete.realLevi_eq (hd : r.IsDiscrete) (h : r.IsMaximalCentralizingTorus I) :
    D.realLevi c I = D.realForm c :=
  (isDiscrete_iff.mp hd) I (r.isMaximalCentralizingTorus_iff.mp h).1.1
    (r.isMaximalCentralizingTorus_iff.mp h).1.2

open CategoryTheory in
/-- Discreteness is preserved by conjugation in the full L-group, even when
the conjugating element changes the localization. -/
theorem IsDiscrete.of_conjugate {d : absoluteGaloisGroup k} {s : D.RealParameter d}
    (hd : r.IsDiscrete) (g : D.LGroup ℂ)
    (hg : ∀ w, g * r.val.weil w * g⁻¹ = s.val.weil w) : s.IsDiscrete := by
  intro J hJ hs y
  let e := CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g⁻¹
  let φ : D.complexDual ≅ D.complexDual := ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk e)
  let I := J.comapOfSurjective e.toBialgHom e.surjective
  have hI : torusCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.quotient D.complexDual I) :=
    ((torusCommHopfAlgProperty ℂ).prop_iff_of_iso
      (FiniteTypeCommHopfAlgCat.quotientIsoOfIso φ J)).mpr hJ
  have he := D.mem_dualCentralizer_comap_iff J g⁻¹ e (D.mul_realIncl_mul_inv g⁻¹)
  have hr : Set.range r.val.weil ⊆ ↑(D.dualCentralizer I) := by
    rintro _ ⟨w, rfl⟩
    have h := (he _).mpr (hs (Set.mem_range_self w))
    simp only [← hg, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at h
    exact h
  apply (he _).mp
  let x : D.LGroup ℂ := g⁻¹ * SemidirectProduct.inl y * (g⁻¹)⁻¹
  have hx : x.right = 1 := by simp [x]
  change x ∈ D.dualCentralizer I
  rw [← SemidirectProduct.inl_left_of_right_eq_one hx]
  exact hd I hI hr x.left

/-- On changing the real localization the maximal torus can be transported
by the action of the full L-group, even when its action on the dual is outer.
The resulting isomorphism identifies the two factorizations on every point. -/
theorem IsMaximalCentralizingTorus.exists_conjugate {d : absoluteGaloisGroup k}
    {s : D.RealParameter d} (h : r.IsMaximalCentralizingTorus I) (g : D.LGroup ℂ)
    (hg : ∀ w, g * r.val.weil w * g⁻¹ = s.val.weil w) :
    ∃ J : HopfIdeal ℂ D.complexDual, s.IsMaximalCentralizingTorus J ∧
      ∃ f : D.realLevi c I ≃ₜ* D.realLevi d J, ∀ y,
        (f y).val = g * y.val * g⁻¹ := by
  let e := CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g
  have he := D.mul_realIncl_mul_inv g
  have hd : g.right * c * g.right⁻¹ = d := by
    simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      r.property, s.property] using congrArg SemidirectProduct.right (hg j)
  refine ⟨I.comapOfSurjective e.toBialgHom e.surjective, ?_, ?_⟩
  · have hset : Set.range s.val.weil = MulAut.conj g '' Set.range r.val.weil := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun w ↦ (hg w).symm)
    rw [IsMaximalCentralizingTorus, hset, Set.centralizer_image]
    rw [BialgEquiv.isMaximalTorusIn_comapOfSurjective_iff]
    have hpre : e.toBialgHom.mapDomain ⁻¹'
        (D.realIncl ⁻¹' (MulAut.conj g '' (Set.range r.val.weil).centralizer)) =
        D.realIncl ⁻¹' (Set.range r.val.weil).centralizer := by
      ext x
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← he, ← MulAut.conj_apply]
      exact (MulAut.conj g).injective.mem_set_image
    rw [hpre]
    exact h
  · let : IsTopologicalGroup (D.LGroup ℂ) := D.topologicalGroup ℂ
    let f : D.LGroup ℂ ≃ₜ* D.LGroup ℂ := ContinuousAut.conj g
    refine ⟨f.ofSubgroups _ _ ?_, fun y ↦ ?_⟩
    · ext y
      obtain ⟨x, rfl⟩ := f.surjective y
      refine f.injective.mem_set_image.trans ?_
      rw [show f x = _ from ContinuousAut.conj_apply g x]
      exact (and_congr (D.mem_realForm_conj_iff g hd x)
        (D.mem_dualCentralizer_comap_iff I g e he x)).symm
    · rw [ContinuousMulEquiv.coe_ofSubgroups_apply]
      exact ContinuousAut.conj_apply g _

end RealParameter

end TauCeti.LanglandsDual.Presentation
