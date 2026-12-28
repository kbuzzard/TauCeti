/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LanglandsDual.AbsoluteRootData.Torus
public import TauCeti.NumberTheory.NumberField.InfinitePlace.MaximalTorus.Transport
import TauCeti.FieldTheory.Normal.RingHom

/-!
# Transport of labelled infinitesimal weights to the absolute character lattice

The archimedean torus for a ground embedding is identified with the torus in the
absolute root datum by conjugation over the complex numbers. The induced map of
character lattices moves the integral infinitesimal weight into the absolute lattice.
The two ground embeddings over a complex place are retained separately.

Choose one prolongation of each ground embedding. Precomposing this prolongation
by a Galois automorphism acts on the weight by the inverse automorphism. This
labels the weights by embeddings of the whole algebraic closure, as required in
Buzzard and Gee, _The conjectural connections between automorphic representations
and Galois representations_, Remark 3.2.3.
-/

public section

noncomputable section

open NumberField TauCeti TauCeti.PointTopology
open Field.absoluteGaloisGroup

namespace TauCeti.LanglandsDual.Labels

section

variable {K Ω : Type*} [Field K] [Field Ω]

/-- The underlying embedding of the ground field. -/
abbrev base (σ : AlgebraicClosure K →+* Ω) : K →+* Ω :=
  σ.comp (algebraMap K (AlgebraicClosure K))

@[simp↓]
theorem base_comp (σ : AlgebraicClosure K →+* Ω) (γ : Field.absoluteGaloisGroup K) :
    base (σ.comp (toAlgEquiv γ).toRingHom) = base σ :=
  RingHom.ext fun x ↦ congrArg σ ((toAlgEquiv γ).commutes x)

variable [IsAlgClosed Ω]

/-- A chosen extension of a ground embedding to the algebraic closure. -/
def prolong (τ : K →+* Ω) : AlgebraicClosure K →+* Ω :=
  letI := τ.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω).toRingHom

@[simp]
theorem base_prolong (τ : K →+* Ω) : base (prolong τ) = τ := by
  let := τ.toAlgebra
  exact RingHom.ext fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω).commutes a

/-- The automorphism relating a given extension of a label to the chosen one. -/
def change (σ : AlgebraicClosure K →+* Ω) : Field.absoluteGaloisGroup K :=
  toAlgEquiv.symm
    (TauCeti.Normal.ringHomEquivProd prolong (fun τ ↦ base_prolong τ) σ).2

theorem change_comp (σ : AlgebraicClosure K →+* Ω) (γ : Field.absoluteGaloisGroup K) :
    change (σ.comp (toAlgEquiv γ).toRingHom) = change σ * γ := by
  simp [change]

@[simp]
theorem change_prolong (τ : K →+* Ω) : change (prolong τ) = 1 := by
  rw [change, TauCeti.Normal.ringHomEquivProd_apply_of_section]
  exact map_one _

/-- The automorphism of the absolute label reconstructs the given embedding
by precomposition with the selected prolongation. -/
@[simp]
theorem prolong_comp_change (σ : AlgebraicClosure K →+* Ω) :
    (prolong (base σ)).comp
      (toAlgEquiv (change σ) : AlgebraicClosure K →+* AlgebraicClosure K) = σ := by
  rw [change, MulEquiv.apply_symm_apply]
  exact TauCeti.Normal.comp_ringHomEquivProd_apply_snd prolong base_prolong σ

end

variable {K : Type} [Field K]
variable {G : ReductiveCommHopfAlgCat.{0} K} (D : AbsoluteRootData G)
  {w : InfinitePlace K} (T : ArchimedeanTori G.obj.obj w) (σ : w.EmbeddingAt)

/-- Complex points with the scalar structure coming from this embedding. -/
abbrev Points (G : ReductiveCommHopfAlgCat.{0} K) (τ : K →+* ℂ) :=
  letI := τ.toAlgebra
  WithConv (G.obj.obj →ₐ[K] ℂ)

/-- The torus of the absolute root datum on complex points for the chosen extension. -/
def absoluteTorus (τ : K →+* ℂ) :
    (Multiplicative D.character →* ℂˣ) →* Points G τ :=
  letI := τ.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] ℂ :=
    { toRingHom := prolong τ, commutes' := DFunLike.congr_fun (base_prolong τ) }
  D.torusAt i

/-- The absolute torus uses the chosen prolongation of the ground embedding. -/
theorem absoluteTorus_eq_torusAt (τ : K →+* ℂ) :
    absoluteTorus D τ =
      letI := τ.toAlgebra
      D.torusAt (R := ℂ)
        { toRingHom := prolong τ, commutes' := DFunLike.congr_fun (base_prolong τ) } :=
  (rfl)

/-- The inclusion of the torus chosen for this archimedean factor. -/
def localTorus :
    (Multiplicative (ULift.{0} (Fin T.rank) →₀ ℤ) →* ℂˣ) →* Points G σ.val :=
  letI := σ.val.toAlgebra
  (TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := ℂ) (A := G.obj.obj)
    (R := ℂ)).symm.toMonoidHom.comp
      ((T.torus σ).coordinateMap.hom.mapDomain.comp
        DiagonalizableGroup.pointsMulEquiv.symm.toMonoidHom)

/-- On torus points, include via the local coordinates and then restrict scalars. -/
theorem localTorus_apply (t : Multiplicative (ULift.{0} (Fin T.rank) →₀ ℤ) →* ℂˣ) :
    localTorus T σ t =
      letI := σ.val.toAlgebra
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := K) (K := ℂ)
        (A := G.obj.obj) (R := ℂ)).symm
          ((T.torus σ).coordinateMap.hom.mapDomain (DiagonalizableGroup.pointsMulEquiv.symm t)) :=
  (rfl)

/-- An identification of maximal tori induced by conjugation on the complex group. -/
structure Identification where
  /-- Transport on characters, including the central directions. -/
  lattice : (ULift.{0} (Fin T.rank) →₀ ℤ) ≃ₗ[ℤ] D.character
  /-- A single point conjugating the two tori. -/
  conjugator : Points G σ.val
  /-- Pullback along the lattice map gives conjugate points in the original group. -/
  compatible : ∀ t : Multiplicative D.character →* ℂˣ,
    localTorus T σ (t.comp (AddEquiv.toMultiplicative lattice.toAddEquiv).toMonoidHom) =
      conjugator * absoluteTorus D σ.val t * conjugator⁻¹

variable {T σ} {U : ArchimedeanTori G.obj.obj w} {D} in
/-- A new parametrization of the same torus changes the lattice coordinates
but keeps the same conjugating element. -/
def Identification.pullback (j : Identification D U σ) (e : T.Reparametrization U) :
    Identification D T σ where
  lattice := (e.lattice σ).trans j.lattice
  conjugator := j.conjugator
  compatible t := by
    let := σ.val.toAlgebra
    rw [← j.compatible]
    let t' := t.comp (AddEquiv.toMultiplicative j.lattice.toAddEquiv).toMonoidHom
    change localTorus T σ
      (t'.comp (AddEquiv.toMultiplicative (e.lattice σ).toAddEquiv).toMonoidHom) =
        localTorus U σ t'
    simp only [localTorus, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← DiagonalizableGroup.pointsMap_pointsMulEquiv_symm_apply,
      DiagonalizableGroup.pointsMap, ← e.compatible, BialgHom.mapDomain_comp]
    rfl

variable {T σ} {U : ArchimedeanTori G.obj.obj w} {D} in
@[simp]
theorem Identification.pullback_lattice_apply (j : Identification D U σ)
    (e : T.Reparametrization U) (m : ULift.{0} (Fin T.rank) →₀ ℤ) :
    (j.pullback e).lattice m = j.lattice (e.lattice σ m) :=
  (rfl)

variable {c : ∀ w : InfinitePlace K, ArchimedeanTori G.obj.obj w}
  (j : ∀ w σ, Identification D (c w) σ)
  (m : ∀ w, (c w).Weight)

/-- Choose the summand belonging to the embedding, including both labels of a complex place. -/
def groundWeight (τ : K →+* ℂ) : D.character :=
  let w := InfinitePlace.mk τ
  (j w ⟨τ, rfl⟩).lattice (m w ⟨τ, rfl⟩)

theorem groundWeight_apply (w : InfinitePlace K) (σ : w.EmbeddingAt) :
    groundWeight D j m σ.val = (j w σ).lattice (m w σ) := by
  rcases σ with ⟨τ, rfl⟩
  rfl

/-- A weight at each absolute label, with the inverse Galois action on changing
the prolongation of a ground embedding. -/
def transportedWeight (σ : AlgebraicClosure K →+* ℂ) : D.character :=
  D.pairing.weightRepresentation
    (D.base.basedAut.subtype.comp D.galoisAction) (change σ)⁻¹
    (groundWeight D j m (base σ))

/-- At the selected prolongation we recover the corresponding summand of the weight. -/
@[simp] theorem transportedWeight_prolong (w : InfinitePlace K) (σ : w.EmbeddingAt) :
    transportedWeight D j m (prolong σ.val) = (j w σ).lattice (m w σ) := by
  simp [transportedWeight, groundWeight_apply]

/-- Precomposition of the label acts contragrediently on weights. -/
theorem transportedWeight_comp (σ : AlgebraicClosure K →+* ℂ) (γ : Field.absoluteGaloisGroup K) :
    transportedWeight D j m (σ.comp (toAlgEquiv γ).toRingHom) =
      D.pairing.weightRepresentation
        (D.base.basedAut.subtype.comp D.galoisAction) γ⁻¹
        (transportedWeight D j m σ) := by
  rw [transportedWeight, transportedWeight, base_comp, change_comp, mul_inv_rev, map_mul]
  rfl

/-- Exactly the families with the inverse Galois transformation rule come from
one integral local weight per embedding at infinity. Both summands at a complex
place are recovered, even when their weights differ. -/
theorem existsUnique_transportedWeight_iff (f : (AlgebraicClosure K →+* ℂ) → D.character) :
    (∃! a, transportedWeight D j a = f) ↔
      ∀ σ : AlgebraicClosure K →+* ℂ, ∀ γ : Field.absoluteGaloisGroup K,
        f (σ.comp (toAlgEquiv γ).toRingHom) =
          D.pairing.weightRepresentation
            (D.base.basedAut.subtype.comp D.galoisAction) γ⁻¹ (f σ) := by
  constructor
  · rintro ⟨a, rfl, _⟩
    exact transportedWeight_comp D j a
  · intro hf
    let a : ∀ w, (c w).Weight := fun w σ ↦ (j w σ).lattice.symm (f (prolong σ.val))
    refine ⟨a, ?_, ?_⟩
    · funext σ
      have h (τ : K →+* ℂ) : groundWeight D j a τ = f (prolong τ) := by
        simp [groundWeight, a]
      rw [transportedWeight, h, ← hf]
      exact congrArg f (prolong_comp_change σ)
    · intro b hb
      funext w σ
      apply (j w σ).lattice.injective
      rw [← transportedWeight_prolong D j b w σ, hb]
      exact ((j w σ).lattice.apply_symm_apply _).symm

/-- The transported weight really is carried by a geometric conjugation of tori for
every extension of the label. One conjugator works for all weights and all points. -/
theorem exists_conj_transportedWeight (w : InfinitePlace K) (σ : w.EmbeddingAt) :
    letI := σ.val.toAlgebra
    ∀ i : AlgebraicClosure K →ₐ[K] ℂ,
      ∃ (e : (ULift.{0} (Fin (c w).rank) →₀ ℤ) ≃ₗ[ℤ] D.character)
        (g : Points G σ.val), (∀ m, transportedWeight D j m i.toRingHom = e (m w σ)) ∧
        ∀ t : Multiplicative D.character →* ℂˣ,
          localTorus (c w) σ (t.comp (AddEquiv.toMultiplicative e.toAddEquiv).toMonoidHom) =
            g * D.torusAt i t * g⁻¹ := by
  let := σ.val.toAlgebra
  intro i
  have h : base i.toRingHom = σ.val := RingHom.ext i.commutes
  let a : AlgebraicClosure K →ₐ[K] ℂ :=
    { toRingHom := prolong σ.val, commutes' := DFunLike.congr_fun (base_prolong σ.val) }
  let γ := change i.toRingHom
  have hi : ∀ x, a (toAlgEquiv γ x) = i x := by
    have he := prolong_comp_change i.toRingHom
    rw [h] at he
    exact DFunLike.congr_fun he
  obtain ⟨g, _, hg⟩ := D.exists_conj_borelPairAt γ i a hi
  let u := (D.galoisAction γ).val.weightEquiv.symm
  refine ⟨(j w σ).lattice.trans u, (j w σ).conjugator * g⁻¹, ?_, ?_⟩
  · intro m
    rw [transportedWeight, h, groundWeight_apply, RootPairing.weightRepresentation_apply,
      MonoidHom.comp_apply, map_inv, map_inv]
    rfl
  · intro t
    let t' := t.comp (AddEquiv.toMultiplicative u.toAddEquiv).toMonoidHom
    rw [← hg t t' (fun _ ↦ rfl)]
    change localTorus (c w) σ
      (t'.comp (AddEquiv.toMultiplicative (j w σ).lattice.toAddEquiv).toMonoidHom) =
        (j w σ).conjugator * g⁻¹ * (g * absoluteTorus D σ.val t' * g⁻¹) *
          ((j w σ).conjugator * g⁻¹)⁻¹
    rw [(j w σ).compatible]
    group

/-- Changing the conjugacies identifying the complex tori acts through the
Weyl group at each absolute label. One element works for all integral weights. -/
theorem exists_weyl_transportedWeight (j' : ∀ w σ, Identification D (c w) σ)
    (τ : AlgebraicClosure K →+* ℂ) :
    ∃ w : D.pairing.weylGroup, ∀ m,
      transportedWeight D j m τ = w.val.weightMap (transportedWeight D j' m τ) := by
  let v := InfinitePlace.mk (base τ)
  let σ : v.EmbeddingAt := ⟨base τ, rfl⟩
  let := (base τ).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] ℂ := { toRingHom := τ, commutes' := fun _ ↦ rfl }
  obtain ⟨e, g, he, hg⟩ := exists_conj_transportedWeight D j v σ i
  obtain ⟨e', g', he', hg'⟩ := exists_conj_transportedWeight D j' v σ i
  obtain ⟨w, hw⟩ :=
    D.exists_weyl_of_torusAt_eq i e e' g g' (localTorus (c v) σ) hg hg'
  refine ⟨w, fun m ↦ ?_⟩
  exact (he m).trans ((hw _).symm.trans (congrArg w.val.weightMap (he' m).symm))

/-- Changing the parametrizations in all summands and pulling back the
identifications preserves the weight at every absolute label. -/
theorem transportedWeight_pullback {c' : ∀ w : InfinitePlace K, ArchimedeanTori G.obj.obj w}
    (j' : ∀ w σ, Identification D (c' w) σ)
    (e : ∀ w, (c w).Reparametrization (c' w))
    (τ : AlgebraicClosure K →+* ℂ) :
    transportedWeight D (fun w σ ↦ (j' w σ).pullback (e w)) m τ =
      transportedWeight D j' (fun w ↦ (e w).weights (m w)) τ := by
  simp only [transportedWeight, groundWeight, Identification.pullback_lattice_apply,
    ArchimedeanTori.Reparametrization.weights_apply]

end TauCeti.LanglandsDual.Labels
