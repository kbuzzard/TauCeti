/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.DualGroup
public import TauCeti.LinearAlgebra.RootSystem.FixedCorootKer
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length

/-!
# Relative position of the two based data in real parabolic induction

The zero roots for the parabolic cocharacter form a standard Levi.
The signs of the other roots may depend on the particular parabolic. The dual inclusion is
required to preserve the pinning. The test on the inducing exponent is
taken only after projection to the real split centre.
-/

public section

noncomputable section

open TauCeti TauCeti.LanglandsDual Field

namespace TauCeti.Langlands.RealInduction

universe u v

variable {K : Type u} [Field K] {G : ReductiveCommHopfAlgCat.{u} K} (D : Presentation G)
  {F : Type v} [Field F] {S : ReductiveCommHopfAlgCat.{v} F} (L : Presentation S)

/-- A standard based Levi of the specified geometric type. The full
character lattice is kept, including its central directions. -/
structure BasedLevi where
  /-- The cocharacter whose zero roots form the root system of the Levi subgroup. -/
  defining : D.absolute.cocharacter
  /-- Restriction of characters to the identified maximal torus of the Levi subgroup. -/
  character : D.absolute.character ≃ₗ[ℤ] L.absolute.character
  /-- The map on cocharacters induced by inclusion of the Levi subgroup. -/
  cocharacter : L.absolute.cocharacter ≃ₗ[ℤ] D.absolute.cocharacter
  pairing : ∀ x y, L.absolute.pairing.toLinearMap (character x) y =
    D.absolute.pairing.toLinearMap x (cocharacter y)
  /-- The inclusion of the roots of the Levi subgroup into the ambient root system. -/
  index : L.absolute.index ↪ D.absolute.index
  range : ∀ i, i ∈ Set.range index ↔
    D.absolute.pairing.toLinearMap (D.absolute.pairing.root i) defining = 0
  root : ∀ i, character (D.absolute.pairing.root (index i)) = L.absolute.pairing.root i
  coroot : ∀ i, cocharacter (L.absolute.pairing.coroot i) = D.absolute.pairing.coroot (index i)
  simple : ∀ i, i ∈ L.absolute.base.support ↔ index i ∈ D.absolute.base.support

namespace BasedLevi

variable {D L} (b : BasedLevi D L)

/-- The given simple root in the ambient dual group. -/
def onSimple (i : L.absolute.base.flip.support) : D.absolute.base.flip.support :=
  ⟨b.index i, (b.simple i).mp i.property⟩

/-- The pinned dual map on the chosen integral models. The pairing
condition exchanges restriction and inclusion on the two tori. -/
structure PinnedEmbedding where
  /-- The coordinate homomorphism of the closed embedding of dual groups. -/
  comap : D.dualGroup →ₐc[ℤ] L.dualGroup
  surjective : Function.Surjective comap
  torus : ∀ (R : Type) [CommRing R]
      (t : Multiplicative L.absolute.cocharacter →* Rˣ),
    comap.mapDomain (L.model.torusPoints t) =
      D.model.torusPoints
        (t.comp (AddEquiv.toMultiplicative b.cocharacter.symm.toAddEquiv).toMonoidHom)
  vectors : ∀ i, Derivation.dualCotangentMap comap (L.model.simpleRootVector i) =
    D.model.simpleRootVector (b.onSimple i)

/-- Project the integral first exponent to the split centre, extending it
by zero on the derived and anti-invariant directions. -/
def SplitExponent (L : Presentation S) (κ : absoluteGaloisGroup F)
    (μ : L.absolute.character) (ν : L.absolute.cocharacter →+ ℝ) : Prop :=
  L.absolute.pairing.flip.IsExtensionFromFixedCorootKer (L.absolute.dualGaloisAction κ).val
    (((Int.castAddHom ℝ).comp (L.absolute.pairing.toLinearMap μ).toAddMonoidHom).comp
      (L.absolute.pairing.flip.fixedCorootKer
            (L.absolute.dualGaloisAction κ).val).subtype.toAddMonoidHom) ν

theorem splitExponent_iff (L : Presentation S) (κ : absoluteGaloisGroup F)
    (μ : L.absolute.character) (ν : L.absolute.cocharacter →+ ℝ) :
    SplitExponent L κ μ ν ↔
      L.absolute.pairing.flip.IsExtensionFromFixedCorootKer (L.absolute.dualGaloisAction κ).val
        (((Int.castAddHom ℝ).comp (L.absolute.pairing.toLinearMap μ).toAddMonoidHom).comp
          (L.absolute.pairing.flip.fixedCorootKer
            (L.absolute.dualGaloisAction κ).val).subtype.toAddMonoidHom) ν :=
  Iff.rfl

/-- The exponent on the split centre has just one extension vanishing on
the derived directions and invariant under the real Galois involution. -/
theorem existsUnique_splitExponent (L : Presentation S) {κ : absoluteGaloisGroup F}
    (hκ : κ * κ = 1) (μ : L.absolute.character) : ∃! ν, SplitExponent L κ μ ν := by
  have := L.model.finite_index
  have := L.model.isReduced
  have := L.absolute.pairing.flip.finite_weylGroup_of_base L.absolute.base.flip
  have hs : L.absolute.dualGaloisAction κ * L.absolute.dualGaloisAction κ = 1 := by
    rw [← map_mul, hκ, map_one]
  unfold SplitExponent
  apply RootPairing.IsExtensionFromFixedCorootKer.existsUnique
  exact congrArg Subtype.val hs

/-- The coroots for the Lie algebra of the unipotent radical are the
ones whose roots have strictly positive pairing with the defining
cocharacter. Pairing with the projected exponent is weakly positive. -/
def InChamber (κ : absoluteGaloisGroup F) (μ : L.absolute.character) : Prop :=
  ∃ ν, SplitExponent L κ μ ν ∧ ∀ i,
    0 < D.absolute.pairing.toLinearMap (D.absolute.pairing.root i) b.defining →
      0 ≤ ν (b.cocharacter.symm (D.absolute.pairing.coroot i))

theorem inChamber_iff_exists (κ : absoluteGaloisGroup F) (μ : L.absolute.character) :
    b.InChamber κ μ ↔
      ∃ ν, SplitExponent L κ μ ν ∧ ∀ i,
        0 < D.absolute.pairing.toLinearMap (D.absolute.pairing.root i) b.defining →
          0 ≤ ν (b.cocharacter.symm (D.absolute.pairing.coroot i)) :=
  Iff.rfl

/-- Given the projected exponent, test its signs directly. -/
theorem inChamber_iff {κ : absoluteGaloisGroup F} (hκ : κ * κ = 1)
    {μ : L.absolute.character} {ν : L.absolute.cocharacter →+ ℝ}
    (hν : SplitExponent L κ μ ν) :
    b.InChamber κ μ ↔ ∀ i,
      0 < D.absolute.pairing.toLinearMap (D.absolute.pairing.root i) b.defining →
        0 ≤ ν (b.cocharacter.symm (D.absolute.pairing.coroot i)) := by
  refine ⟨?_, fun h ↦ ⟨ν, hν, h⟩⟩
  rintro ⟨ν', hν', hp⟩
  rwa [← (existsUnique_splitExponent L hκ μ).unique hν' hν]

theorem inChamber_zero (κ : absoluteGaloisGroup F) : b.InChamber κ 0 := by
  refine ⟨0, ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩, fun _ _ ↦ le_refl _⟩
  intro y
  simp

theorem InChamber.of_surjective {κ : absoluteGaloisGroup F} {μ : L.absolute.character}
    (hs : Function.Surjective b.index) {ν : L.absolute.cocharacter →+ ℝ}
    (hν : SplitExponent L κ μ ν) : b.InChamber κ μ := by
  refine ⟨ν, hν, fun i hi ↦ ?_⟩
  exact (hi.ne ((b.range i).mp (hs i)).symm).elim

variable (δ : D.absolute.base.basedAut)

/-- Move a based Levi by an automorphism of the ambient based datum.
The action on cocharacters is the inverse transpose of the character action. -/
def translate : BasedLevi D L where
  defining := δ.val.coweightEquiv.symm b.defining
  character := δ.val.weightEquiv.symm.trans b.character
  cocharacter := b.cocharacter.trans δ.val.coweightEquiv.symm
  pairing x y := by
    obtain ⟨z, rfl⟩ := δ.val.weightEquiv.surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, b.pairing,
      LinearEquiv.trans_apply, δ.val.toLinearMap_weightEquiv, LinearEquiv.apply_symm_apply]
  index := b.index.trans δ.val.indexEquiv.toEmbedding
  range i := by
    obtain ⟨j, rfl⟩ := δ.val.indexEquiv.surjective i
    have hs : δ.val.indexEquiv j ∈ Set.range (b.index.trans δ.val.indexEquiv.toEmbedding) ↔
        j ∈ Set.range b.index := by
      simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Equiv.apply_eq_iff_eq]
    rw [hs, b.range]
    exact iff_of_eq (congrArg (· = 0) (δ.val.root'_coweightEquiv j b.defining).symm)
  root i := by
    rw [LinearEquiv.trans_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      ← δ.val.toHom.root_weightMap_apply, δ.val.weightEquiv_symm_weightMap, b.root]
  coroot i := by
    rw [LinearEquiv.trans_apply, b.coroot, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, LinearEquiv.symm_apply_eq]
    simp only [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
      Equiv.symm_apply_apply]
  simple i := by
    rw [b.simple, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    have h := RootPairing.Base.mem_basedAut_iff.mp δ.property
    have hs : δ.val.indexEquiv (b.index i) ∈ δ.val.indexEquiv '' ↑D.absolute.base.support ↔
        b.index i ∈ D.absolute.base.support := δ.val.indexEquiv.injective.mem_set_image
    rw [h] at hs
    exact hs.symm

theorem translate_defining :
    (b.translate δ).defining = δ.val.coweightEquiv.symm b.defining :=
  (rfl)

theorem translate_character :
    (b.translate δ).character = δ.val.weightEquiv.symm.trans b.character :=
  (rfl)

theorem translate_cocharacter :
    (b.translate δ).cocharacter = b.cocharacter.trans δ.val.coweightEquiv.symm :=
  (rfl)

theorem translate_index :
    (b.translate δ).index = b.index.trans δ.val.indexEquiv.toEmbedding :=
  (rfl)

/-- The same projected exponent works in the transported chamber. -/
theorem inChamber_translate_iff (κ : absoluteGaloisGroup F) (μ : L.absolute.character) :
    (b.translate δ).InChamber κ μ ↔ b.InChamber κ μ := by
  unfold InChamber
  refine exists_congr fun ν ↦ and_congr_right fun _ ↦ ?_
  refine δ.val.indexEquiv.surjective.forall.trans (forall_congr' fun i ↦ ?_)
  have hc : δ.val.coweightEquiv (D.absolute.pairing.coroot (δ.val.indexEquiv i)) =
      D.absolute.pairing.coroot i := by
    simp [RootPairing.Hom.coroot_coweightMap_apply]
  have hp : D.absolute.pairing.toLinearMap (D.absolute.pairing.root (δ.val.indexEquiv i))
      (b.translate δ).defining =
      D.absolute.pairing.toLinearMap (D.absolute.pairing.root i) b.defining :=
    δ.val.root'_coweightEquiv i _
  have hs : (b.translate δ).cocharacter.symm (D.absolute.pairing.coroot (δ.val.indexEquiv i)) =
      b.cocharacter.symm (D.absolute.pairing.coroot i) := congrArg b.cocharacter.symm hc
  rw [hs, hp]

variable {b} (σ : absoluteGaloisGroup K)

/-- Applying the pinned automorphism on the ambient group changes the
embedding of the dual Levi by the corresponding based action. -/
def PinnedEmbedding.translate (e : b.PinnedEmbedding) :
    (b.translate (D.absolute.galoisAction σ)).PinnedEmbedding where
  comap := e.comap.comp ((D.lift.coordinate (D.absolute.splittingMap σ))⁻¹).asIso.hom.hom
  surjective := by
    apply Function.Surjective.comp e.surjective
    let f := ((D.lift.coordinate (D.absolute.splittingMap σ))⁻¹).asIso
    exact (_root_.CommHopfAlgCat.ofIso f).surjective
  torus := by
    intro R _ t
    rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, e.torus,
      ← TauCeti.CommHopfAlgCat.pointsAction_apply]
    change ((D.finiteAction R).comp D.absolute.splittingMap.toMonoidHom) σ
      (D.model.torusPoints _) = _
    rw [← D.galoisActionOnPoints_factor, D.galoisActionOnPoints_torus]
    apply congrArg
    refine MonoidHom.ext fun y ↦ ?_
    rw [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
      AbsoluteRootData.dualGaloisAction_def, RootPairing.Base.subtype_comp_dualGaloisAction,
      RootPairing.weightRepresentation_dualGaloisAction, RootPairing.dualGaloisRepresentation_apply,
      RootPairing.dualGaloisAction_apply, RootPairing.Equiv.autFlip_smul_coweight, map_inv,
      RootPairing.Equiv.coweightEquiv_inv]
    rfl
  vectors := by
    intro i
    rw [Derivation.dualCotangentMap_comp, LinearMap.comp_apply, e.vectors,
      CategoryTheory.Aut.inv_asIso, CategoryTheory.Iso.symm_hom,
      D.lift.dualCotangentMap_simpleRootVector]
    apply congrArg
    apply Subtype.ext
    rw [RootPairing.Base.coe_basedAutSupportPerm_apply]
    change ((D.absolute.base.dualGaloisAction D.absolute.splittingAction
      (D.absolute.splittingMap σ)).val.indexEquiv (b.index i)) =
        (D.absolute.galoisAction σ).val.indexEquiv (b.index i)
    rw [RootPairing.Base.dualGaloisAction_apply, RootPairing.Base.coe_basedAutFlip_apply,
      RootPairing.Equiv.indexEquiv_autFlip, AbsoluteRootData.galoisAction_def]
    let : Normal K D.absolute.splittingField.toIntermediateField :=
      D.absolute.splittingField.isGalois.to_normal
    exact congrArg (fun τ ↦ (D.absolute.splittingAction τ).val.indexEquiv (b.index i))
      (IntermediateField.restrictNormalContinuousMonoidHom_val_apply
        D.absolute.splittingField.toIntermediateField σ)

theorem PinnedEmbedding.translate_comap (e : b.PinnedEmbedding) :
    (e.translate σ).comap =
      e.comap.comp ((D.lift.coordinate (D.absolute.splittingMap σ))⁻¹).asIso.hom.hom :=
  (rfl)

theorem PinnedEmbedding.translate_mapDomain (e : b.PinnedEmbedding)
    {R : Type*} [CommRing R] (x : L.Points R) :
    (e.translate σ).comap.mapDomain x = D.galoisActionOnPoints R σ (e.comap.mapDomain x) := by
  rw [PinnedEmbedding.translate, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    Presentation.galoisActionOnPoints_factor, MonoidHom.comp_apply, Presentation.finiteAction,
    TauCeti.CommHopfAlgCat.pointsAction_apply]
  rfl

/-- Equivariance of the inclusion follows the same conjugation rule as the
Galois component of a real parameter. -/
theorem translate_character_action {c d : absoluteGaloisGroup K} {κ : absoluteGaloisGroup F}
    (hd : σ * c * σ⁻¹ = d)
    (hb : ∀ y, b.character ((D.absolute.galoisAction c).val.weightMap y) =
      (L.absolute.galoisAction κ).val.weightMap (b.character y)) (y : D.absolute.character) :
    (b.translate (D.absolute.galoisAction σ)).character
      ((D.absolute.galoisAction d).val.weightMap y) =
      (L.absolute.galoisAction κ).val.weightMap
        ((b.translate (D.absolute.galoisAction σ)).character y) := by
  let a := D.absolute.galoisAction
  obtain ⟨z, rfl⟩ := (a σ).val.weightEquiv.surjective y
  have he : (a d).val.weightMap ((a σ).val.weightEquiv z) =
      (a σ).val.weightEquiv ((a c).val.weightMap z) := by
    have h : d * σ = σ * c := by rw [← hd, inv_mul_cancel_right]
    have h' := congrArg a h
    rw [map_mul, map_mul] at h'
    exact congrArg (fun g ↦ g.val.weightMap z) h'
  change b.character ((a σ).val.weightEquiv.symm
    ((a d).val.weightMap ((a σ).val.weightEquiv z))) =
      (L.absolute.galoisAction κ).val.weightMap
        (b.character ((a σ).val.weightEquiv.symm ((a σ).val.weightEquiv z)))
  rw [he, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hb]

end BasedLevi

end TauCeti.Langlands.RealInduction
