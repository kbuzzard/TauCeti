/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.TorusEmbedding
public import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.MonoidAlgebra.CharEval.Lattice

/-!
# Testing semilinear identities on a split maximal torus

The two embeddings of the coefficients may differ by a field automorphism.
An identity of regular functions on the rational points of a split torus
over a domain with infinitely many units also holds over its algebras.
-/

public section

open WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base}
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  {R S : Type*} [CommSemiring R] [CommSemiring S] [iR : Algebra k R] [iS : Algebra k S]

private abbrev CoordinateLattice (r : ℕ) := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)

section

variable [ConnectedSpace (PrimeSpectrum k)]
  (M : T.RootModel B b) (e : X →ₗ[ℤ] X) (σ : k ≃+* k)

private noncomputable def transportCoordinates :
    MonoidAlgebra k (CoordinateLattice.{u} r) →+* MonoidAlgebra k (CoordinateLattice.{u} r) :=
  let d := M.characterEquiv.toLinearMap ∘ₗ e ∘ₗ M.characterEquiv.symm.toLinearMap
  (MonoidAlgebra.mapDomainRingHom k d.toAddMonoidHom.toMultiplicative).comp
    (MonoidAlgebra.mapRingHom (CoordinateLattice.{u} r) σ.symm.toRingHom)

private theorem eval_transportCoordinates
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i))))
    (z : MonoidAlgebra k (CoordinateLattice.{u} r)) :
    f ((M.torusPoint t).ofConv (M.transportCoordinates e σ z)) =
      (M.torusPoint t').ofConv z := by
  suffices h : (f.comp (M.torusPoint t).ofConv.toRingHom).comp
      (M.transportCoordinates e σ) = (M.torusPoint t').ofConv.toRingHom from
    DFunLike.congr_fun h z
  apply MonoidAlgebra.ringHom_ext <;> intro v <;>
    rw [RingHom.comp_apply, RingHom.comp_apply, transportCoordinates, RingHom.comp_apply,
      MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, map_one]
  · change f ((M.torusPoint t).ofConv (algebraMap k _ (σ.symm v))) =
      (M.torusPoint t').ofConv (algebraMap k _ v)
    rw [AlgHom.commutes, AlgHom.commutes, hf, RingEquiv.apply_symm_apply]
  · have h := M.eval_torusPoint t (M.characterEquiv (e (M.characterEquiv.symm v.toAdd)))
    rw [LinearEquiv.symm_apply_apply] at h
    exact (congrArg (fun u : Rˣ ↦ f u) h).trans
      ((ht _).symm.trans (congrArg Units.val (M.eval_torusPoint t' v.toAdd).symm))

end

variable [IsDomain k] (M : T.RootModel B b) (e : X →ₗ[ℤ] X) (σ : k ≃+* k)

/-- It suffices to check compatibility with a change of scalars and characters
on points over the original domain, provided it has infinitely many units. -/
theorem torus_apply_of_semilinear [Infinite kˣ] (x y : H)
    (h : ∀ s : Multiplicative X →* kˣ, ∃ s' : Multiplicative X →* kˣ,
      (∀ i : X, (s' (.ofAdd i) : k) = σ (s (.ofAdd (e i)))) ∧
      σ ((M.torus s).ofConv x) = (M.torus s').ofConv y)
    (f : R →+* S) (hf : ∀ z : k, f (algebraMap k R z) = algebraMap k S (σ z))
    (t : Multiplicative X →* Rˣ) (t' : Multiplicative X →* Sˣ)
    (ht : ∀ i : X, (t' (.ofAdd i) : S) = f (t (.ofAdd (e i)))) :
    f ((M.torus t).ofConv x) = (M.torus t').ofConv y := by
  have he : T.coordinateMap.hom x = M.transportCoordinates e σ (T.coordinateMap.hom y) := by
    apply MonoidAlgebra.eq_of_forall_algHom_apply_eq_of_projective
      (X := ULift.{u} (Fin r) →₀ ℤ) (R := k) (A := k)
    intro g
    obtain ⟨s, hs⟩ := M.torusPoint.surjective (toConv g)
    have hg : (M.torusPoint s).ofConv = g := congrArg ofConv hs
    obtain ⟨s', ht', hxy⟩ := h s
    rw [M.torus_apply, M.torus_apply] at hxy
    rw [← hg]
    apply σ.injective
    exact hxy.trans (M.eval_transportCoordinates e σ σ.toRingHom (fun _ ↦ rfl) s s' ht' _).symm
  rw [M.torus_apply, M.torus_apply, he]
  exact M.eval_transportCoordinates e σ f hf t t' ht _

end TauCeti.SplitMaximalTorus.RootModel
