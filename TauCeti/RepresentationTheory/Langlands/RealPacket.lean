/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Coinduced
public import TauCeti.RepresentationTheory.Langlands.RealInduction
public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.BasedLevi
public import TauCeti.RepresentationTheory.Langlands.RelativeDiscreteSeries
public import TauCeti.RepresentationTheory.Langlands.RealComparison
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.RepresentationTheory.Automorphic.LAlgebraic

/-!
# The real packet relation for a given infinite factor

Use the given embedding of the ground field into its real completion.
The maps to the real group, to the Levi and to the
complexification come from the same real cocharacter. One conjugator
identifies the torus and the cocharacter with the standard ones.
The induction uses the same globalization as the square-integrability test.
See Adams and Vogan, Definitions 4.10 and 6.15 and Lemmas 6.13–6.14.
-/

public section

noncomputable section

open TauCeti TauCeti.PointTopology TauCeti.LanglandsDual TauCeti.AdelicPoints
open TauCeti.GaloisRep WithConv NumberField Field CategoryTheory
open scoped NumberField TensorProduct

namespace TauCeti.Langlands.RealInduction

variable {K : Type} [Field K] {G : ReductiveCommHopfAlgCat.{0} K}
  {w : InfinitePlace K} {c : absoluteGaloisGroup K} {hc : IsComplexConjugation w c}

variable [Algebra K ℝ] (h : RealPlaceEmbedding hc)

/-- Coordinate algebra of the original group after extension to the real field. -/
abbrev realRing (G : ReductiveCommHopfAlgCat.{0} K) := ℝ ⊗[K] G.obj.obj

variable (G)

/-- View a real point as a point of the original group over the completion at this place. -/
def _root_.TauCeti.GaloisRep.RealPlaceEmbedding.completion :
    WithConv (realRing G →ₐ[ℝ] ℝ) →* InfiniteLocalPoints K G.obj.obj w :=
  (_root_.AlgHom.mapValue
      (InfinitePlace.Completion.realContinuousAlgEquiv hc.isReal
        h.algebraMap_eq).toAlgEquiv.toAlgHom).comp
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := ℝ) (A := G.obj.obj)
      (R := ℝ)).symm.toMonoidHom

/-- Evaluation in the completion only uses the underlying real place. -/
theorem _root_.TauCeti.GaloisRep.RealPlaceEmbedding.completion_apply
    (x : WithConv (realRing G →ₐ[ℝ] ℝ)) (f : G.obj.obj) :
    (h.completion G x).ofConv f =
      InfinitePlace.Completion.ofReal w (x.ofConv (1 ⊗ₜ[K] f)) := by
  rw [RealPlaceEmbedding.completion, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.baseChangePointsMulEquiv_symm_apply]
  exact InfinitePlace.Completion.realContinuousAlgEquiv_apply _ _ _

variable {G} (l : realRing G →ₐc[ℝ] LaurentPolynomial ℝ)

/-- A real Levi in the given real form, with a reductive presentation.
Both coordinate algebras are quotients of a finite type algebra, so
their cotangent spaces are automatically finite-dimensional. -/
structure Levi where
  /-- The reductive real group used to describe the inducing factors. -/
  group : ReductiveCommHopfAlgCat.{0} ℝ
  /-- Identification of this group with the Levi defined by the real cocharacter. -/
  identify : group.obj.obj ≅ leviGroup l

variable {l} (M : Levi l)

/-- View a real point of the Levi subgroup as a point of the chosen reductive group. -/
def Levi.toPoints : WithConv (leviGroup l →ₐ[ℝ] ℝ) →* WithConv (M.group.obj.obj →ₐ[ℝ] ℝ) :=
  M.identify.hom.hom.mapDomain

/-- Include the complex points of the chosen Levi in the original group. -/
def Levi.inclusionComplex : WithConv (M.group.obj.obj →ₐ[ℝ] ℂ) →*
    WithConv (realRing G →ₐ[ℝ] ℂ) :=
  (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of ℝ (realRing G))
    (Cocharacter.leviDefiningHopfIdeal l)).hom.mapDomain.comp M.identify.inv.hom.mapDomain

/-- The real Levi for induction and the complex Levi for the type test give
the same inclusion after extending scalars on a real point. -/
theorem Levi.inclusionComplex_toPoints (x : WithConv (leviGroup l →ₐ[ℝ] ℝ)) :
    M.inclusionComplex (AlgHom.mapValue (Algebra.ofId ℝ ℂ) (M.toPoints x)) =
      AlgHom.mapValue (Algebra.ofId ℝ ℂ)
        ((CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of ℝ (realRing G))
          (Cocharacter.leviDefiningHopfIdeal l)).hom.mapDomain x) := by
  rw [inclusionComplex, toPoints, MonoidHom.comp_apply, BialgHom.mapDomain_mapValue_apply,
    BialgHom.mapDomain_mapValue_apply]
  congr 2
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun a ↦ ?_
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
    Iso.inv_hom_id_apply]

variable (D : Presentation G)

/-- The absolute torus on complex points, using the extension supplied by the label. -/
def _root_.TauCeti.GaloisRep.RealPlaceEmbedding.geometricTorus
    (t : Multiplicative D.absolute.character →* ℂˣ) :
    WithConv (realRing G →ₐ[ℝ] ℂ) :=
  letI : Algebra K ℂ := Algebra.compHom ℂ (algebraMap K ℝ)
  letI : IsScalarTower K ℝ ℂ := .of_algebraMap_eq' rfl
  let i : AlgebraicClosure K →ₐ[K] ℂ :=
    {toRingHom := h.embedding, commutes' := h.embedding_algebraMap}
  TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := ℝ) (A := G.obj.obj) (R := ℂ)
    (D.absolute.torusAt i t)

/-- Changing the label transports the absolute torus through the based Galois
action, up to a single conjugation on complex points of the real group. -/
theorem _root_.TauCeti.GaloisRep.RealPlaceEmbedding.exists_conj_geometricTorus
    {d : absoluteGaloisGroup K} {hd : IsComplexConjugation w d}
    (h' : RealPlaceEmbedding hd) (σ : absoluteGaloisGroup K)
    (he : ∀ x, h'.embedding (absoluteGaloisGroup.toAlgEquiv σ x) = h.embedding x) :
    ∃ y : WithConv (realRing G →ₐ[ℝ] ℂ), ∀ t t' : Multiplicative D.absolute.character →* ℂˣ,
      (∀ x, t' (.ofAdd x) = t (.ofAdd ((D.absolute.galoisAction σ).val.weightEquiv.symm x))) →
      y * h'.geometricTorus D t' * y⁻¹ = h.geometricTorus D t := by
  let : Algebra K ℂ := Algebra.compHom ℂ (algebraMap K ℝ)
  let : IsScalarTower K ℝ ℂ := .of_algebraMap_eq' rfl
  let i : AlgebraicClosure K →ₐ[K] ℂ :=
    {toRingHom := h.embedding, commutes' := h.embedding_algebraMap}
  let j : AlgebraicClosure K →ₐ[K] ℂ :=
    {toRingHom := h'.embedding, commutes' := h'.embedding_algebraMap}
  obtain ⟨g, _, hg⟩ := D.absolute.exists_conj_borelPairAt σ i j he
  let q := TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := ℝ) (A := G.obj.obj) (R := ℂ)
  refine ⟨q g, fun t t' ht ↦ ?_⟩
  change q g * q (D.absolute.torusAt j t') * (q g)⁻¹ = q (D.absolute.torusAt i t)
  rw [← map_inv, ← map_mul, ← map_mul, hg t t' ht]

end TauCeti.Langlands.RealInduction

open TauCeti TauCeti.PointTopology TauCeti.LanglandsDual TauCeti.GaloisRep
open WithConv Field NumberField
open scoped SemidirectProduct NumberField TensorProduct

namespace TauCeti.Langlands.RealInduction

attribute [local instance 2000] Ring.toIntAlgebra

section

universe u

variable {K : Type u} [Field K] {G : ReductiveCommHopfAlgCat.{u} K}
  {D : Presentation G} {S : ReductiveCommHopfAlgCat.{0} ℝ} {L : Presentation S}
  {c : absoluteGaloisGroup K}
  {κ : absoluteGaloisGroup ℝ}

/-- The standard L-Levi identification on the two generators of the
real Galois form. Its target is the centralizer in the original L-group. -/
structure Transport (b : BasedLevi D L)
    (r : D.RealParameter c) (s : L.RealParameter κ) where
  /-- The torus whose centralizer gives the real L-Levi. -/
  torus : HopfIdeal ℂ D.complexDual
  maximal : r.IsMaximalCentralizingTorus torus
  based : ∀ y, b.character ((D.absolute.galoisAction c).val.weightMap y) =
    (L.absolute.galoisAction κ).val.weightMap (b.character y)
  /-- The embedding of the pinned connected dual of the Levi in the ambient dual. -/
  dual : b.PinnedEmbedding
  /-- One conjugating element for the connected group and the lift of conjugation. -/
  x : D.Points ℂ
  /-- The identification that carries the inducing parameter to the given real parameter. -/
  identify : L.realForm κ ≃ₜ* D.realLevi c torus
  connected : ∀ y : L.Points ℂ,
    SemidirectProduct.inl x *
      (identify ⟨SemidirectProduct.inl y,
        (L.mem_realForm_iff κ _).mpr (Subgroup.zpowers κ).one_mem⟩).val *
        (SemidirectProduct.inl x)⁻¹ = SemidirectProduct.inl (dual.comap.mapDomain y)
  lift : SemidirectProduct.inl x *
      (identify ⟨SemidirectProduct.inr κ,
        (L.mem_realForm_iff κ _).mpr (Subgroup.mem_zpowers κ)⟩).val *
        (SemidirectProduct.inl x)⁻¹ = SemidirectProduct.inr c
  compatible : ∀ z,
    (identify ⟨s.val.weil z, (L.mem_realForm_iff κ _).mpr (s.right_mem z)⟩).val = r.val.weil z

variable {b : BasedLevi D L} {r : D.RealParameter c}
  {s : L.RealParameter κ}

/-- On a point over the nth power of complex conjugation, the pinned identification
is forced by its values on the connected dual and the distinguished lift. -/
theorem Transport.identify_apply (t : Transport b r s) (y : L.realForm κ) (n : ℤ)
    (hn : y.val.right = κ ^ n) :
    SemidirectProduct.inl t.x * (t.identify y).val * (SemidirectProduct.inl t.x)⁻¹ =
      SemidirectProduct.inl (t.dual.comap.mapDomain y.val.left) *
        SemidirectProduct.inr (c ^ n) := by
  let a : L.realForm κ :=
    ⟨SemidirectProduct.inl y.val.left, (L.mem_realForm_iff κ _).mpr (Subgroup.zpowers κ).one_mem⟩
  let d : L.realForm κ :=
    ⟨SemidirectProduct.inr κ, (L.mem_realForm_iff κ _).mpr (Subgroup.mem_zpowers κ)⟩
  have hy : y = a * d ^ n := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_zpow]
    change y.val = SemidirectProduct.inl y.val.left * SemidirectProduct.inr κ ^ n
    rw [← map_zpow, ← hn, SemidirectProduct.inl_left_mul_inr_right]
  let f : L.realForm κ →* D.LGroup ℂ :=
    (MulAut.conj (SemidirectProduct.inl t.x)).toMonoidHom.comp
      ((D.realLevi c t.torus).subtype.comp t.identify.toMonoidHom)
  have ha : f a = SemidirectProduct.inl (t.dual.comap.mapDomain y.val.left) := t.connected _
  have hd : f d = SemidirectProduct.inr c := t.lift
  change f y = _
  rw [congrArg f hy, map_mul, map_zpow, ha, hd, map_zpow]

/-- The transport compares the entire Weil homomorphism after
factorization, including its value at j. -/
theorem Transport.weil (t : Transport b r s) (z : ClassFieldTheory.WeilGroupReal) :
    t.identify ⟨s.val.weil z, (L.mem_realForm_iff κ _).mpr (s.right_mem z)⟩ =
      Presentation.RealParameter.toRealLevi t.maximal z := by
  apply Subtype.ext
  rw [Presentation.RealParameter.toRealLevi_apply]
  exact t.compatible z

/-- The embedding of the local form is algebraic on its connected part.
On coordinate algebras, extend the pinned Levi embedding to ℂ and undo
the conjugation that placed the Levi in standard position. -/
theorem Transport.exists_identify_realIncl (t : Transport b r s) :
    ∃ τ : D.complexDual →ₐc[ℂ] L.complexDual, ∀ a,
      (t.identify ⟨L.realIncl a, L.realIncl_mem_realForm κ a⟩).val =
        D.realIncl (τ.mapDomain a) := by
  let g : D.LGroup ℂ := SemidirectProduct.inl t.x
  let σ := CommHopfAlgCat.semidirectConjugationBialgEquiv D.coordinateAction g⁻¹
  have hσ := D.mul_realIncl_mul_inv g⁻¹
  let φ := _root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id ℂ ℂ) t.dual.comap
  refine ⟨φ.comp σ.toBialgHom, fun a ↦ ?_⟩
  have he : g * (t.identify ⟨L.realIncl a, L.realIncl_mem_realForm κ a⟩).val * g⁻¹ =
      D.realIncl (φ.mapDomain a) := by
    simp only [L.realIncl_eq_inl, D.realIncl_eq_inl, φ,
      BialgHom.baseChangePointsMulEquiv_symm_mapDomain]
    exact t.connected _
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← hσ, inv_inv, ← he]
  group

/-- The involution calculated in the inducing Levi is precisely the involution
calculated in the original group under the same L-Levi identification.
This follows from the Weil homomorphism even though the point (i,i) is
not on the real Deligne torus. -/
theorem Transport.alpha (t : Transport b r s) :
    t.identify ⟨s.alpha, s.alpha_mem_realForm⟩ =
      Presentation.RealParameter.leviAlpha t.maximal := by
  obtain ⟨τ, hτ⟩ := t.exists_identify_realIncl
  apply Subtype.ext
  simp only [Presentation.RealParameter.coe_leviAlpha, Presentation.RealParameter.alpha_def]
  exact s.val.map_involutionAt_subgroup r.val (L.realIncl_mem_realForm κ)
    (fun z ↦ (L.mem_realForm_iff κ _).mpr (s.right_mem z))
    ((D.realLevi c t.torus).subtype.comp t.identify.toMonoidHom)
    τ hτ t.compatible (Units.mk0 Complex.I Complex.I_ne_zero)

/-- The real comparison can be tested on the inducing parameter. Transport the
involution to the ambient L-group before comparing connected conjugacy classes. -/
theorem Transport.matchesReal_iff (t : Transport b r s) {R : Type*} [CommRing R]
    [TopologicalSpace R] (ι : ℂ ≃+* R) (ρ : D.Parameter R) :
    D.MatchesReal ι ρ r ↔
      D.dualClass
        ((Langlands.LGroup.mapValueMulEquiv D.coordinateAction ι.toIntAlgEquiv).symm (ρ.val c)) =
        D.dualClass (t.identify ⟨s.alpha, s.alpha_mem_realForm⟩).val := by
  rw [D.matchesReal_iff, t.alpha, Presentation.RealParameter.coe_leviAlpha]

/-- A change of real localization transports the torus, the L-Levi identification
and both parts of the pinning condition. The inducing real parameter stays fixed. -/
theorem Transport.of_relabel {d : absoluteGaloisGroup K} {r' : D.RealParameter d}
    (t : Transport b r s) (g : D.LGroup ℂ)
    (hg : ∀ w, g * r.val.weil w * g⁻¹ = r'.val.weil w) :
    Nonempty (Transport (b.translate (D.absolute.galoisAction g.right)) r' s) := by
  have hd : g.right * c * g.right⁻¹ = d := by
    simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      r.property, r'.property] using
        congrArg SemidirectProduct.right (hg ClassFieldTheory.WeilGroupReal.j)
  obtain ⟨J, hJ, e, he⟩ := t.maximal.exists_conjugate g hg
  let f := t.identify.trans e
  let z : D.LGroup ℂ := SemidirectProduct.inr g.right
  let u := z * SemidirectProduct.inl t.x * g⁻¹
  have hu : SemidirectProduct.inl u.left * g = z * SemidirectProduct.inl t.x := by
    have hr : u.right = 1 := by
      simp only [u, z, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one, mul_inv_cancel]
    rw [SemidirectProduct.inl_left_of_right_eq_one hr, inv_mul_cancel_right]
  have ha (v : L.realForm κ) :
      SemidirectProduct.inl u.left * (f v).val * (SemidirectProduct.inl u.left)⁻¹ =
        z * (SemidirectProduct.inl t.x * (t.identify v).val *
          (SemidirectProduct.inl t.x)⁻¹) * z⁻¹ := by
    rw [ContinuousMulEquiv.trans_apply, he, ← mul_assoc, ← mul_assoc, hu,
      mul_assoc (_ * _), ← mul_inv_rev, hu, mul_inv_rev]
    simp only [mul_assoc]
  refine ⟨⟨J, hJ, BasedLevi.translate_character_action g.right hd t.based,
    t.dual.translate g.right, u.left, f, ?_, ?_, ?_⟩⟩
  · intro y
    rw [ha, t.connected, t.dual.translate_mapDomain, SemidirectProduct.inl_aut, map_inv]
  · rw [ha, t.lift, ← hd, map_mul, map_mul, map_inv]
  · intro w
    rw [ContinuousMulEquiv.trans_apply, he, t.compatible, hg]

end

variable {K : Type} [Field K] {G : ReductiveCommHopfAlgCat.{0} K}
  {D : Presentation G} {c : absoluteGaloisGroup K}
  {w : InfinitePlace K} {hc : IsComplexConjugation w c}
  [Algebra K ℝ] (h : RealPlaceEmbedding hc)
  {l : realRing G →ₐc[ℝ] LaurentPolynomial ℝ} (M : Levi l)

/-- Identify the actual real cocharacter with the one used to test the
signs of roots, using the same conjugator for the based torus of the Levi. -/
def HasType {L : Presentation M.group} (b : BasedLevi D L) : Prop :=
  ∃ x : WithConv (realRing G →ₐ[ℝ] ℂ),
    (∀ t : Multiplicative D.absolute.character →* ℂˣ,
      M.inclusionComplex (Labels.absoluteTorus L.absolute (algebraMap ℝ ℂ)
        (t.comp (AddEquiv.toMultiplicative b.character.symm.toAddEquiv).toMonoidHom)) =
          x * h.geometricTorus D t * x⁻¹) ∧
    ∀ u : ℂˣ, Cocharacter.pointsHom ℂ l u =
      x * h.geometricTorus D (D.absolute.pairing.cocharacterHom b.defining u) * x⁻¹

theorem hasType_iff {L : Presentation M.group} (b : BasedLevi D L) :
    HasType h M b ↔
      ∃ x : WithConv (realRing G →ₐ[ℝ] ℂ),
        (∀ t : Multiplicative D.absolute.character →* ℂˣ,
          M.inclusionComplex (Labels.absoluteTorus L.absolute (algebraMap ℝ ℂ)
            (t.comp (AddEquiv.toMultiplicative b.character.symm.toAddEquiv).toMonoidHom)) =
              x * h.geometricTorus D t * x⁻¹) ∧
        ∀ u : ℂˣ, Cocharacter.pointsHom ℂ l u =
          x * h.geometricTorus D (D.absolute.pairing.cocharacterHom b.defining u) * x⁻¹ :=
  Iff.rfl

/-- The same real Levi has the transported geometric type. Both the torus
embedding and the defining cocharacter require the same conjugating point. -/
theorem HasType.of_relabel {h : RealPlaceEmbedding hc} {M : Levi l}
    {L : Presentation M.group} {b : BasedLevi D L} (ht : HasType h M b)
    {d : absoluteGaloisGroup K} {hd : IsComplexConjugation w d}
    (h' : RealPlaceEmbedding hd) (σ : absoluteGaloisGroup K)
    (he : ∀ x, h'.embedding (absoluteGaloisGroup.toAlgEquiv σ x) = h.embedding x) :
    HasType h' M (b.translate (D.absolute.galoisAction σ)) := by
  obtain ⟨y, hy⟩ := h.exists_conj_geometricTorus D h' σ he
  obtain ⟨x, hT, hl⟩ := ht
  let a := (D.absolute.galoisAction σ).val
  have h (t t' : Multiplicative D.absolute.character →* ℂˣ)
      (ht' : ∀ z, t' (.ofAdd z) = t (.ofAdd (a.weightEquiv.symm z))) :
      x * y * h'.geometricTorus D t' * (x * y)⁻¹ = x * h.geometricTorus D t * x⁻¹ := by
    rw [← hy t t' ht', mul_inv_rev]
    simp only [mul_assoc]
  refine ⟨x * y, fun t' ↦ ?_, fun u ↦ ?_⟩
  · let t := t'.comp (AddEquiv.toMultiplicative a.weightEquiv.toAddEquiv).toMonoidHom
    have heq (z) : t' (.ofAdd z) = t (.ofAdd (a.weightEquiv.symm z)) :=
      congrArg t' (congrArg Multiplicative.ofAdd (a.weightEquiv.apply_symm_apply z).symm)
    rw [h t t' heq, BasedLevi.translate_character]
    exact hT t
  · rw [hl, BasedLevi.translate_defining]
    symm
    apply h
    intro z
    obtain ⟨z, rfl⟩ := a.weightEquiv.surjective z
    rw [LinearEquiv.symm_apply_apply, RootPairing.cocharacterHom_apply,
      RootPairing.cocharacterHom_apply]
    change u ^ D.absolute.pairing.toLinearMap (a.weightEquiv z)
      (a.coweightEquiv.symm b.defining) = u ^ D.absolute.pairing.toLinearMap z b.defining
    rw [a.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]

end TauCeti.Langlands.RealInduction

open TauCeti TauCeti.AdelicPoints TauCeti.PointTopology TauCeti.LanglandsDual TauCeti.GaloisRep
open NumberField Field
open scoped Manifold ContDiff NumberField TensorProduct

namespace TauCeti.Langlands.RealInduction

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold
attribute [local instance 2000] Ring.toIntAlgebra

universe v₁ v₂ v₃

variable {K : Type} [Field K] [NumberField K] {G : ReductiveCommHopfAlgCat.{0} K}
  {aux : AutomorphicData K G.obj.obj} (π : AutomorphicRepresentation.{0, 0} aux)
  (D : Presentation.{0, v₁, v₂, v₃} G) {w : InfinitePlace K} {c : absoluteGaloisGroup K}
  {hc : IsComplexConjugation w c}

section

variable [Algebra K ℝ] (h : RealPlaceEmbedding hc) {l : realRing G →ₐc[ℝ] LaurentPolynomial ℝ}
  (M : Levi l) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (σ : ContRepresentation ℂ (RealPoints.points M.group.obj.obj) W)

/-- The quotient of normalized induction for the actual infinite factor.
Right translation acts on functions on the given completion. -/
def IsLanglandsQuotient : Prop :=
  (π.infiniteFactor w).rep.IsQuotientOfCoind
    ((h.completion G).comp
      (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of ℝ (realRing G))
        (Cocharacter.parabolicDefiningHopfIdeal l)).hom.mapDomain)
    (normalizedAction l (σ.toRepresentation.comp M.toPoints))
    (aux.compactSubgroup w).subtype (TensorProduct.mk ℝ ℂ _ 1)

theorem isLanglandsQuotient_iff :
    IsLanglandsQuotient π h M σ ↔
      (π.infiniteFactor w).rep.IsQuotientOfCoind
        ((h.completion G).comp
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of ℝ (realRing G))
            (Cocharacter.parabolicDefiningHopfIdeal l)).hom.mapDomain)
        (normalizedAction l (σ.toRepresentation.comp M.toPoints))
        (aux.compactSubgroup w).subtype (TensorProduct.mk ℝ ℂ _ 1) :=
  Iff.rfl

variable (r : D.RealParameter c)

/-- The given real Levi, discrete parameter and globalization satisfy the
induction criterion for the infinite factor. The exponent and the chamber
condition use the same weight. -/
structure Induces (L : Presentation M.group) (b : BasedLevi D L)
    (κ : absoluteGaloisGroup ℝ) (s : L.RealParameter κ)
    (m : RealPoints.Model.{0} M.group.obj.obj) (N : m.IrreducibleAdmissible.{0})
    (μ : L.absolute.character) : Prop where
  conjugation : ComplexEmbedding.IsConj (Labels.prolong (algebraMap ℝ ℂ)) κ
  hasType : HasType h M b
  transport : Nonempty (Transport b r s)
  discrete : RealPoints.RelativeDiscrete L s m N σ μ
  chamber : b.InChamber κ μ
  quotient : IsLanglandsQuotient π h M σ

end

/-- The representation belongs to the packet of r if the indicated
induction has its infinite factor as a quotient. No packet is supplied
as an input. -/
def InPacket (hc : IsComplexConjugation w c) (r : D.RealParameter c) : Prop :=
    ∃ (_ : Algebra K ℝ) (h : RealPlaceEmbedding hc) (l : realRing G →ₐc[ℝ] LaurentPolynomial ℝ)
      (M : Levi l) (L : Presentation.{0, v₁, v₂, v₃} M.group) (b : BasedLevi D L)
      (κ : absoluteGaloisGroup ℝ) (s : L.RealParameter κ)
      (m : RealPoints.Model.{0} M.group.obj.obj) (N : m.IrreducibleAdmissible.{0})
      (μ : L.absolute.character)
      (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (σ : ContRepresentation ℂ (RealPoints.points M.group.obj.obj) W),
        Induces π D h M σ r L b κ s m N μ

theorem inPacket_iff (hc : IsComplexConjugation w c) (r : D.RealParameter c) :
    InPacket π D hc r ↔
      ∃ (_ : Algebra K ℝ) (h : RealPlaceEmbedding hc)
          (l : realRing G →ₐc[ℝ] LaurentPolynomial ℝ) (M : Levi l)
          (L : Presentation.{0, v₁, v₂, v₃} M.group) (b : BasedLevi D L)
          (κ : absoluteGaloisGroup ℝ) (s : L.RealParameter κ)
          (m : RealPoints.Model.{0} M.group.obj.obj) (N : m.IrreducibleAdmissible.{0})
          (μ : L.absolute.character)
          (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
          (σ : ContRepresentation ℂ (RealPoints.points M.group.obj.obj) W),
            Induces π D h M σ r L b κ s m N μ :=
  Iff.rfl

variable {D π} {π' : AutomorphicRepresentation.{0, 0} aux}

/-- A surjection onto another infinite factor carries packet membership with it.
Compose the quotient map and retain the same normalized inducing data. -/
theorem InPacket.map {r : D.RealParameter c} (h : InPacket π D hc r)
    (q : (π.infiniteFactor w).rep.Hom (π'.infiniteFactor w).rep) (hq : Function.Surjective q) :
    InPacket π' D hc r := by
  obtain ⟨A, e, l, M, L, b, κ, s, m, N, μ, W, nW, iW, σ, hc', ht, tr, hd, hμ, hq'⟩ := h
  refine ⟨A, e, l, M, L, b, κ, s, m, N, μ, W, nW, iW, σ, hc', ht, tr, hd, hμ, ?_⟩
  unfold IsLanglandsQuotient at hq' ⊢
  exact GKModule.IsQuotientOfCoind.map hq' q hq

/-- Replacing both the parameter and its real localization by conjugates
preserves packet membership. The normalized induction and quotient are unchanged. -/
theorem InPacket.of_relabel {d : absoluteGaloisGroup K} {r : D.RealParameter c}
    {r' : D.RealParameter d} (h : InPacket π D hc r) (hd : IsComplexConjugation w d)
    (g : D.LGroup ℂ) (he : ∀ z, g * r.val.weil z * g⁻¹ = r'.val.weil z) :
    InPacket π D hd r' := by
  have hd' : (g.right⁻¹)⁻¹ * c * g.right⁻¹ = d := by
    simpa only [inv_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      r.property, r'.property] using
        congrArg SemidirectProduct.right (he ClassFieldTheory.WeilGroupReal.j)
  subst d
  obtain ⟨A, e, l, M, L, b, κ, s, m, N, μ, W, nW, iW, σ, hc', ht, ⟨t⟩, hs, hμ, hq⟩ := h
  let e' := e.comp g.right⁻¹
  have hg (x) : e'.embedding (absoluteGaloisGroup.toAlgEquiv g.right x) = e.embedding x := by
    rw [RealPlaceEmbedding.comp_embedding_apply]
    exact congrArg e.embedding ((absoluteGaloisGroup.toAlgEquiv g.right).symm_apply_apply x)
  refine ⟨A, e', l, M, L, b.translate (D.absolute.galoisAction g.right), κ, s, m, N, μ,
    W, nW, iW, σ, hc', ht.of_relabel e' g.right hg, t.of_relabel g he, hs,
    (b.inChamber_translate_iff _ _ _).mpr hμ, ?_⟩
  have hcq : e'.completion G = e.completion G := by
    refine MonoidHom.ext fun x ↦ WithConv.ofConv_injective (AlgHom.ext fun f ↦ ?_)
    rw [RealPlaceEmbedding.completion_apply, RealPlaceEmbedding.completion_apply]
  unfold IsLanglandsQuotient at hq ⊢
  rw [hcq]
  exact hq

theorem inPacket_iff_of_relabel {d : absoluteGaloisGroup K}
    {r : D.RealParameter c} {r' : D.RealParameter d} (hd : IsComplexConjugation w d)
    (g : D.LGroup ℂ) (he : ∀ z, g * r.val.weil z * g⁻¹ = r'.val.weil z) :
    InPacket π D hc r ↔ InPacket π D hd r' := by
  refine ⟨fun h ↦ h.of_relabel hd g he, fun h ↦ h.of_relabel hc g⁻¹ (fun z ↦ ?_)⟩
  rw [← he, inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]

/-- The real packet depends only on the dual conjugacy class of the
Weil homomorphism. The inducing representation and quotient are unchanged. -/
theorem inPacket_iff_of_conjugate {r r' : D.RealParameter c} (x : D.Points ℂ)
    (he : ∀ w, SemidirectProduct.inl x * r.val.weil w * (SemidirectProduct.inl x)⁻¹ =
      r'.val.weil w) : InPacket π D hc r ↔ InPacket π D hc r' :=
  inPacket_iff_of_relabel hc (SemidirectProduct.inl x) he

end TauCeti.Langlands.RealInduction
