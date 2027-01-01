/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.PositiveSplitCenter
public import TauCeti.Geometry.Lie.Tangent.ComplexDerivation
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Infinitesimal
public import TauCeti.RepresentationTheory.GKModule.SquareIntegrable
public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.Cocharacter
public import TauCeti.RepresentationTheory.Automorphic.RadicalSign
public import TauCeti.RepresentationTheory.Langlands.InfinitesimalWeight
public import TauCeti.RepresentationTheory.Langlands.RealLevi
public import TauCeti.RepresentationTheory.GKModule.RealPoints
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Real group and relative discrete series data

Use the full real group with its point topology. The elliptic part of the
test uses the quotient by the positive split centre and the action of
central signs on a full maximal compact. Restrict complex regular functions to real
points and differentiate at the identity. Compare the first exponent of the Weil
parameter with the integral infinitesimal character up to conjugacy
in the connected dual. See Adams and Vogan, Proposition 4.6 and
Definition 6.6.
-/

public section

noncomputable section

open TauCeti TauCeti.PointTopology
open TauCeti.Lie TauCeti.Bialgebra TauCeti.Cocharacter WithConv Manifold
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.RealPoints

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {H : Type} [CommRing H] [HopfAlgebra ℝ H] (m : Model.{0} H)

namespace Model

/-- The sign, as an actual element of the compact subgroup. -/
def sign (a : H →ₐc[ℝ] LaurentPolynomial ℝ)
    (ha : HopfAlgebra.IsCentralPoint (WithConv.toConv a.toAlgHom)) : m.K :=
  ⟨pointsHom ℝ a (-1), ha.pointsHom_neg_one_mem_of_maximal_isCompact m.maximal⟩

@[simp]
theorem coe_sign (a : H →ₐc[ℝ] LaurentPolynomial ℝ)
    (ha : HopfAlgebra.IsCentralPoint (WithConv.toConv a.toAlgHom)) :
    (m.sign a ha : points H) = pointsHom ℝ a (-1) := (rfl)

theorem sign_sq (a : H →ₐc[ℝ] LaurentPolynomial ℝ)
    (ha : HopfAlgebra.IsCentralPoint (WithConv.toConv a.toAlgHom)) :
    (m.sign a ha) ^ 2 = 1 := by
  apply Subtype.ext
  change (pointsHom ℝ a (-1)) ^ 2 = 1
  rw [← map_pow, neg_one_sq, map_one]

end Model

end TauCeti.RealPoints

open TauCeti TauCeti.LanglandsDual TauCeti.PointTopology
open TauCeti.Lie TauCeti.Bialgebra WithConv Manifold LieAlgebra
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.RealPoints

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- The character lattice of the split torus of rank `n`. -/
abbrev lattice (n : ℕ) := ULift.{0} (Fin n) →₀ ℤ

/-- The complex coordinate ring of that torus. -/
abbrev torusAlgebra (n : ℕ) := MonoidAlgebra ℂ (Multiplicative (lattice n))

/-- The tangent space at the identity, computed using the counit. -/
abbrev torusTangent (n : ℕ) :=
  Derivation ℂ (torusAlgebra n) (CounitAlgebra ℂ (torusAlgebra n) ℂ)

variable {S : ReductiveCommHopfAlgCat.{0} ℝ} (L : Presentation S)
  (m : Model.{0} S.obj.obj)

/-- A parametrized maximal torus of the complexification of the real group `S`. -/
abbrev GeometricTorus (S : ReductiveCommHopfAlgCat.{0} ℝ) (n : ℕ) :=
  SplitMaximalTorus ℂ (CommHopfAlgCat.baseChange (K := ℂ) S.obj.obj) n

/-- Evaluate the torus inclusion at a complex point given by its values on characters. -/
def torusPoints {n : ℕ} (T : GeometricTorus S n) :
    (Multiplicative (lattice n) →* ℂˣ) →* WithConv (S.obj.obj →ₐ[ℝ] ℂ) :=
  (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℝ) (K := ℂ) (A := S.obj.obj)
    (R := ℂ)).symm.toMonoidHom.comp
      (T.coordinateMap.hom.mapDomain.comp DiagonalizableGroup.pointsMulEquiv.symm.toMonoidHom)

/-- Evaluate the torus point on a function of the real group. -/
theorem torusPoints_apply {n : ℕ} (T : GeometricTorus S n)
    (t : Multiplicative (lattice n) →* ℂˣ) (x : S.obj.obj) :
    (torusPoints T t).ofConv x =
      (DiagonalizableGroup.pointsMulEquiv.symm t :
        WithConv (torusAlgebra n →ₐ[ℂ] ℂ)).ofConv (T.coordinateMap.hom (1 ⊗ₜ[ℝ] x)) := by
  rw [torusPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgHom.baseChangePointsMulEquiv_symm_apply, MonoidHom.comp_apply,
    BialgHom.mapDomain_apply_apply, MulEquiv.coe_toMonoidHom]

/-- The torus point determines all its character values. -/
theorem torusPoints_injective {n : ℕ} (T : GeometricTorus S n) :
    Function.Injective (torusPoints T) :=
  (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℝ) (K := ℂ) (A := S.obj.obj)
    (R := ℂ)).symm.injective.comp <|
      (BialgHom.mapDomain_injective_of_surjective _ T.surjective).comp
        DiagonalizableGroup.pointsMulEquiv.symm.injective

/-- Both the integral lattice and the Cartan coordinates must refer to this
same torus. The ambient conjugation fixes its identification with the based datum. -/
structure Coordinates where
  [reductive : HasCentralRadical ℂ m.complexLieAlgebra]
  /-- A Cartan subalgebra of the derived Lie algebra. -/
  cartan : LieSubalgebra ℂ (derivedSeries ℂ m.complexLieAlgebra 1)
  [isCartan : cartan.IsCartanSubalgebra]
  /-- A maximal torus of the complex group to which the Cartan coordinates refer. -/
  torus : GeometricTorus S L.absolute.rank
  /-- Identify the characters of this torus with the absolute character lattice. -/
  identify : lattice L.absolute.rank ≃ₗ[ℤ] L.absolute.character
  /-- An element of the complex group implementing the identification of tori. -/
  conjugator : WithConv (S.obj.obj →ₐ[ℝ] ℂ)
  /-- Conjugation by the specified element induces the chosen lattice identification. -/
  compatible : ∀ t : Multiplicative L.absolute.character →* ℂˣ,
    torusPoints torus (t.comp (AddEquiv.toMultiplicative identify.toAddEquiv).toMonoidHom) =
      conjugator * Labels.absoluteTorus L.absolute (algebraMap ℝ ℂ) t * conjugator⁻¹
  /-- Identify the centre and the Cartan subalgebra together with the Lie algebra of the torus. -/
  tangent : (center ℂ m.complexLieAlgebra × cartan) ≃ₗ[ℂ] torusTangent L.absolute.rank
  /-- Both descriptions act identically on regular functions at the identity. -/
  commutes : ∀ (z : center ℂ m.complexLieAlgebra) (x : cartan) (a : ℂ ⊗[ℝ] S.obj.obj),
    CounitAlgebra.algEquivSelf ℂ _ ℂ
      (derivationCompLieHom (B := ℂ) torus.coordinateMap.hom (tangent (z, x)) a) =
    complexLeftInvariantDerivation 𝓘(ℝ, m.E) (points S.obj.obj) (z.val + x.val.val) (m.eval a) 1

attribute [instance] Coordinates.isCartan

variable {L m} (c : Coordinates L m) (D : m.IrreducibleAdmissible.{0})

/-- The ordinary infinitesimal character, in the same normalization as
the infinite factor of the automorphic representation. It suffices to test one
positive system by `TauCeti.forall_hasInfinitesimalWeight_iff`. -/
def Coordinates.HasWeight (μ : L.absolute.character) : Prop :=
  letI := c.reductive
  let χ := (DiagonalizableGroup.characterToTangentDual ℂ ℂ
    (Additive.ofMul (Multiplicative.ofAdd (c.identify.symm μ)))).comp c.tangent.toLinearMap
  ∀ b, HasInfinitesimalWeight b D.V (χ.comp (.inl ℂ _ _)) (χ.comp (.inr ℂ _ _))

theorem Coordinates.hasWeight_iff (μ : L.absolute.character) :
    c.HasWeight D μ ↔
      letI := c.reductive
      let χ := (DiagonalizableGroup.characterToTangentDual ℂ ℂ
        (Additive.ofMul (Multiplicative.ofAdd (c.identify.symm μ)))).comp c.tangent.toLinearMap
      ∀ b, HasInfinitesimalWeight b D.V (χ.comp (.inl ℂ _ _)) (χ.comp (.inr ℂ _ _)) :=
  Iff.rfl

end TauCeti.RealPoints

open TauCeti.LanglandsDual Field
open scoped SemidirectProduct

namespace TauCeti.RealPoints

attribute [local instance 2000] Ring.toIntAlgebra

variable {S : ReductiveCommHopfAlgCat.{0} ℝ} (L : Presentation S)
  {κ : absoluteGaloisGroup ℝ} (r : L.RealParameter κ)

/-- The conjugacy class of the first exponent must equal the class attached
to the weight used in the infinitesimal-character test. -/
def IsFirstExponent (μ : L.absolute.character) : Prop :=
  Presentation.DualCocharacter.classOf (D := L)
      (TauCeti.Bialgebra.TensorProduct.projectLeft.comp r.val.torus) =
    Presentation.DualCocharacter.classOf (D := L) (L.weightCocharacter ℂ μ)

theorem isFirstExponent_iff (μ : L.absolute.character) :
    IsFirstExponent L r μ ↔
      Presentation.DualCocharacter.classOf (D := L)
          (TauCeti.Bialgebra.TensorProduct.projectLeft.comp r.val.torus) =
        Presentation.DualCocharacter.classOf (D := L) (L.weightCocharacter ℂ μ) :=
  Iff.rfl

/-- A different representative of the same Weyl orbit gives the same test. -/
theorem isFirstExponent_weyl_iff (μ : L.absolute.character) (w : L.absolute.pairing.weylGroup) :
    IsFirstExponent L r (w.val.weightMap μ) ↔ IsFirstExponent L r μ := by
  rw [IsFirstExponent, IsFirstExponent, L.classOf_weightCocharacter_weyl]

open TauCeti.Cocharacter TauCeti.Langlands TauCeti.LanglandsDual.Presentation in
/-- Conjugating the Weil homomorphism by a dual point conjugates its first exponent
by that same point. In particular, the test against an integral weight is unchanged. -/
theorem isFirstExponent_iff_of_conjugate {s : L.RealParameter κ} (g : L.Points ℂ)
    (hg : ∀ w, SemidirectProduct.inl g * r.val.weil w * (SemidirectProduct.inl g)⁻¹ =
      s.val.weil w) (μ : L.absolute.character) :
    IsFirstExponent L r μ ↔ IsFirstExponent L s μ := by
  let x : L.LGroup ℂ := SemidirectProduct.inl g
  have he : (r.conjugate x).val = s.val := by
    apply AlgebraicRealParameter.weil_injective
    exact ContinuousMonoidHom.ext fun w ↦ (r.conjugate_weil x w).trans (hg w)
  have ht : TauCeti.Bialgebra.TensorProduct.projectLeft.comp s.val.torus =
      DualCocharacter.conj (D := L)
        (TauCeti.Bialgebra.TensorProduct.projectLeft.comp r.val.torus) g := by
    apply pointsHom_injective (A := ℂ) Function.injective_id
    refine MonoidHom.ext fun z ↦ ?_
    apply complexDualInclusion_injective (L.galoisActionOnPoints ℂ)
    change L.realIncl _ = L.realIncl _
    rw [pointsHom_projectLeft_comp, ← he, r.conjugate_torus,
      pairPointsHom_comp, ← L.mul_realIncl_mul_inv x, L.realIncl_eq_inl, L.realIncl_eq_inl,
      ← pointsHom_projectLeft_comp, ← DualCocharacter.points_apply, ← DualCocharacter.points_apply,
      DualCocharacter.points_conj_apply, map_mul, map_mul, map_inv]
  rw [IsFirstExponent, IsFirstExponent, ht, DualCocharacter.classOf_conj]

/-- Evaluate an algebraic character of the dual on the complex points
of its integral model. -/
def evaluate : GroupLike ℂ L.complexDual →* (L.Points ℂ →* ℂˣ) :=
  MonoidHom.mk' (fun χ ↦ (χ.characterValue ℂ).comp
    (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := ℂ)
      (A := L.dualGroup) (R := ℂ)).toMonoidHom) fun χ ψ ↦
    MonoidHom.ext fun _ ↦ GroupLike.characterValue_mul χ ψ _

/-- Evaluate by passing from the integral model to the complex group. -/
theorem evaluate_apply (χ : GroupLike ℂ L.complexDual) (g : L.Points ℂ) :
    evaluate L χ g = χ.characterValue ℂ
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℤ) (K := ℂ) g) := by
  simp [evaluate]

/-- The character corresponding to a cocharacter of the centre agrees
on the full dual torus and is invariant under the real Galois action. -/
structure IsDualCharacter (y : L.absolute.cocharacter)
    (χ : GroupLike ℂ L.complexDual) : Prop where
  /-- The restriction to the dual torus is the character specified by `y`. -/
  torus : ∀ t : Multiplicative L.absolute.cocharacter →* ℂˣ,
    evaluate L χ (L.model.torusPoints t) = t (.ofAdd y)
  /-- The character is invariant under the pinned action of the real Galois group. -/
  invariant : ∀ γ g, evaluate L χ (L.galoisActionOnPoints ℂ γ g) = evaluate L χ g

end TauCeti.RealPoints

open TauCeti TauCeti.PointTopology TauCeti.LanglandsDual TauCeti.Cocharacter
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal Field
open scoped ContDiff Manifold SemidirectProduct

namespace TauCeti.RealPoints

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold
attribute [local instance 2000] Ring.toIntAlgebra

variable {S : ReductiveCommHopfAlgCat.{0} ℝ} (L : Presentation S)
  {κ : absoluteGaloisGroup ℝ} (r : L.RealParameter κ)
  (m : Model.{0} S.obj.obj) (D : m.IrreducibleAdmissible.{0})

/-- Test the sign in the given maximal compact by pushing the
Weil parameter to the split GL₁ L-group. -/
def RadicalSigns : Prop :=
  ∀ (a : S.obj.obj →ₐc[ℝ] LaurentPolynomial ℝ)
      (ha : HopfAlgebra.IsCentralPoint (WithConv.toConv a.toAlgHom)),
    ∃ (y : L.absolute.cocharacter) (χ : GroupLike ℂ L.complexDual)
      (hχ : IsDualCharacter L y χ),
      (∀ t : ℂˣ, pointsHom ℂ a t =
        Labels.absoluteTorus L.absolute (algebraMap ℝ ℂ)
          (L.absolute.pairing.cocharacterHom y t)) ∧
        D.rep.ρ.HasRadicalSign (m.sign a ha) r.val.weil.toMonoidHom (evaluate L χ) hχ.invariant

theorem radicalSigns_iff :
    RadicalSigns L r m D ↔
      ∀ (a : S.obj.obj →ₐc[ℝ] LaurentPolynomial ℝ)
          (ha : HopfAlgebra.IsCentralPoint (WithConv.toConv a.toAlgHom)),
        ∃ (y : L.absolute.cocharacter) (χ : GroupLike ℂ L.complexDual),
          IsDualCharacter L y χ ∧
          (∀ t : ℂˣ, pointsHom ℂ a t =
            Labels.absoluteTorus L.absolute (algebraMap ℝ ℂ)
              (L.absolute.pairing.cocharacterHom y t)) ∧
          ∀ v, D.rep.ρ (m.sign a ha) v = (evaluate L χ (r.val.weil j).left : ℂ) • v := by
  simp only [RadicalSigns, Representation.hasRadicalSign_iff, exists_prop]
  rfl

/-- The radical test only uses the conjugacy class of the image of j. -/
theorem radicalSigns_iff_of_isConj {κ' : absoluteGaloisGroup ℝ} (s : L.RealParameter κ')
    (h : IsConj (r.val.weil j) (s.val.weil j)) :
    RadicalSigns L r m D ↔ RadicalSigns L s m D := by
  unfold RadicalSigns
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ exists_congr fun y ↦
    exists_congr fun χ ↦ exists_congr fun hχ ↦ and_congr_right fun _ ↦ ?_
  exact Representation.hasRadicalSign_congr _ _ _ (Representation.Equiv.refl _) h

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (σ : ContRepresentation ℂ (points S.obj.obj) W)

/-- A relative discrete series parameter with a realizing representation
and a representative of the integral infinitesimal character. -/
structure RelativeDiscrete (μ : L.absolute.character) : Prop where
  /-- The parameter lies in no proper L-Levi. -/
  discrete : r.IsDiscrete
  /-- The given Hilbert globalization becomes square-integrable modulo the positive split centre
  after a positive twist. -/
  squareIntegrable : D.rep.IsEssentiallySquareIntegrableGlobalization
    (TauCeti.LieAlgebra.includeRight ℝ _ ℂ).toLinearMap
    (positiveSplitCenter ℝ S.obj.obj ℝ) σ
  /-- The integral weight represents the infinitesimal character on the module. -/
  weight : ∃ f : Coordinates L m, f.HasWeight D μ
  /-- The first exponent of the parameter gives precisely this dual cocharacter class. -/
  first : IsFirstExponent L r μ
  /-- Every central sign acts as predicted by the Weil parameter. -/
  signs : RadicalSigns L r m D

/-- The relative discrete series test is insensitive to a change of representative
of the parameter in its connected conjugacy class. -/
theorem RelativeDiscrete.of_conjugate {r s : L.RealParameter κ} {μ : L.absolute.character}
    (h : RelativeDiscrete L r m D σ μ) (g : L.Points ℂ)
    (hg : ∀ w, SemidirectProduct.inl g * r.val.weil w * (SemidirectProduct.inl g)⁻¹ =
      s.val.weil w) :
    RelativeDiscrete L s m D σ μ where
  discrete := h.discrete.of_conjugate (SemidirectProduct.inl g) hg
  squareIntegrable := h.squareIntegrable
  weight := h.weight
  first := (isFirstExponent_iff_of_conjugate L r g hg μ).mp h.first
  signs := (radicalSigns_iff_of_isConj L r m D s
    (isConj_iff.mpr ⟨SemidirectProduct.inl g, hg j⟩)).mp h.signs

end TauCeti.RealPoints
