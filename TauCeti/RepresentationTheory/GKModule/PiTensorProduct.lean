/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.TensorProduct
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.Tensor.Pi.GFinite

/-!
# Tensor products of modules for a product of Harish-Chandra pairs

Given the identifications of the compact group and the Lie algebra with the
products of the local groups and Lie algebras, form the tensor product of
the corresponding modules. The compact group acts factor by factor. The
Lie algebra acts by summing over the factors. Tensor products of local
morphisms preserve identities and composition.

In GaloisParametersForLAlgebraicRepresentations §2.1 the finite index set
consists of the infinite places of a number field. The Lie algebra comparison
and action work over a commutative ring. Bundling the resulting module with
the compact group action uses a field.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti.PiTensorProduct

namespace TauCeti.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {ι : Type*} {k K L : Type*} [CommRing k] [Monoid K] [LieRing L] [LieAlgebra k L]
  {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)] [∀ i, LieAlgebra k (𝔤 i)]

/-- An identification of a pair with a product, respecting the adjoint actions. -/
structure ProductEquiv (Ad : Representation k K L)
    (α : ∀ i, Representation k (G i) (𝔤 i)) where
  /-- The multiplicative coordinates, applied to compact groups in the real case. -/
  compact : K ≃* ∀ i, G i
  /-- The Lie algebra as the product of the local Lie algebras. -/
  lie : L ≃ₗ⁅k⁆ ∀ i, 𝔤 i
  /-- Under the two identifications the group action is the product action. -/
  map_ad : ∀ g X i, lie (Ad g X) i = α i (compact g i) (lie X i)

namespace ProductEquiv

variable {Ad : Representation k K L} {α : ∀ i, Representation k (G i) (𝔤 i)}
  (p : ProductEquiv Ad α)

include p in
/-- The action on the product preserves brackets if the local actions do. -/
theorem isLieAction [∀ i, (α i).IsLieAction] : Ad.IsLieAction where
  map_lie g X Y := by
    apply (show Function.Injective p.lie from p.lie.injective)
    rw [p.lie.map_lie]
    funext i
    simp only [p.map_ad, p.lie.map_lie, LieAlgebra.Pi.bracket_apply,
      Representation.IsLieAction.map_lie]

variable [Fintype ι] [DecidableEq ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]

/-- The Lie ring action on the tensor product in the given coordinates. -/
abbrev lieRingModule : LieRingModule L (⨂[k] i, V i) :=
  LieRingModule.compLieHom (⨂[k] i, V i) ((LieModule.piTensorProduct k 𝔤 V).comp p.lie.toLieHom)

/-- The Lie ring action is linear over the coefficient ring. -/
theorem lieModule : letI := p.lieRingModule V; LieModule k L (⨂[k] i, V i) :=
  LieModule.compLieHom (⨂[k] i, V i) ((LieModule.piTensorProduct k 𝔤 V).comp p.lie.toLieHom)

variable {V}

/-- Differentiate one tensor factor at a time. -/
theorem lie_tprod (X : L) (v : ∀ i, V i) :
    letI := p.lieRingModule V
    ⁅X, PiTensorProduct.tprod k v⁆ =
      ∑ i, PiTensorProduct.tprod k (Function.update v i ⁅p.lie X i, v i⁆) := by
  exact LieModule.piTensorProduct_tprod k 𝔤 V (p.lie X) v

end ProductEquiv

end CommRing

/-- Morphisms from a module on an indexed tensor product agree if they agree on pure
tensors. The representation on the target need not be a tensor product. -/
@[ext]
theorem Hom.piTensorProduct_ext {ι k K L : Type*} [Field k] [Monoid K] [LieRing L] [LieAlgebra k L]
    {Ad : Representation k K L} [Ad.IsLieAction]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [LieRingModule L (⨂[k] i, V i)] [LieModule k L (⨂[k] i, V i)]
    {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
    {M : GKModule Ad (⨂[k] i, V i)} {N : GKModule Ad W} {f g : M.Hom N}
    (h : ∀ v, f (PiTensorProduct.tprod k v) = g (PiTensorProduct.tprod k v)) : f = g := by
  have e : f.toLieModuleHom.toLinearMap = g.toLieModuleHom.toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
      LieModuleHom.coe_toLinearMap, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
      Hom.coe_toLieModuleHom, h]
  refine Hom.ext fun x ↦ ?_
  rw [← Hom.coe_toLieModuleHom, ← Hom.coe_toLieModuleHom g, ← LieModuleHom.coe_toLinearMap,
    e, LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]

namespace ProductEquiv

variable {ι : Type*} {k K L : Type*} [Field k] [Monoid K] [LieRing L] [LieAlgebra k L]
  {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)] [∀ i, LieAlgebra k (𝔤 i)]

variable [Fintype ι] [DecidableEq ι]
  {Ad : Representation k K L} {α : ∀ i, Representation k (G i) (𝔤 i)}
  (p : ProductEquiv Ad α)
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]

variable {V} [∀ i, (α i).IsLieAction]
  (M : ∀ i, GKModule (α i) (V i))

/-- The tensor product in the coordinates specified by the product decomposition. -/
def tensor :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    GKModule Ad (⨂[k] i, V i) := by
  letI := p.isLieAction
  letI := p.lieRingModule V
  letI := p.lieModule V
  refine ⟨(Representation.piExternalTensor (fun i ↦ (M i).ρ)).comp p.compact.toMonoidHom,
    ?_, fun x ↦ (Representation.isGFinite_piExternalTensor (fun i ↦ (M i).isGFinite) x).comp
      p.compact.toMonoidHom⟩
  intro g X x
  let a (i : ι) := (M i).ρ (p.compact g i)
  -- In product coordinates the two actions are the external action and the slot sum.
  change Representation.piExternalTensor (fun i ↦ (M i).ρ) (p.compact g)
      (LieModule.piTensorProduct k 𝔤 V (p.lie X) x) =
    LieModule.piTensorProduct k 𝔤 V (p.lie (Ad g X))
      (Representation.piExternalTensor (fun i ↦ (M i).ρ) (p.compact g) x)
  rw [Representation.piExternalTensor_apply, LieModule.piTensorProduct_apply,
    LieModule.piTensorProduct_apply]
  symm
  refine LinearMap.congr_fun (slotSum_comp_map a ?_) x
  intro i
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, a, p.map_ad, map_lie]

/-- The action on a pure tensor is the tensor of the local actions. -/
@[simp]
theorem tensor_tprod (g : K) (v : ∀ i, V i) :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ g (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i ↦ (M i).ρ (p.compact g i) (v i)) := by
  exact Representation.piExternalTensor_apply_tprod (fun i ↦ (M i).ρ) (p.compact g) v

variable {M} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, LieRingModule (𝔤 i) (W i)] [∀ i, LieModule k (𝔤 i) (W i)]
  {N : ∀ i, GKModule (α i) (W i)}

/-- A family of local morphisms gives a morphism of the tensor products. -/
def tensorHom (q : ∀ i, (M i).Hom (N i)) :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    (p.tensor M).Hom (p.tensor N) := by
  letI := p.isLieAction
  letI := p.lieRingModule V
  letI := p.lieModule V
  letI := p.lieRingModule W
  letI := p.lieModule W
  let f (i : ι) := (q i).toLieModuleHom.toLinearMap
  refine ⟨⟨PiTensorProduct.map f, ?_⟩, ?_⟩
  · intro X v
    -- The bracket for the pulled back module is the tensor action evaluated at p.lie X.
    change PiTensorProduct.map f (LieModule.piTensorProduct k 𝔤 V (p.lie X) v) =
      LieModule.piTensorProduct k 𝔤 W (p.lie X) (PiTensorProduct.map f v)
    exact (LinearMap.congr_fun
      (LieModule.piTensorProduct_comp_map k (fun i ↦ (q i).toLieModuleHom) (p.lie X)) v).symm
  · intro g v
    -- Unfold the group representation pulled back along p.compact before composing maps.
    change PiTensorProduct.map f
        (Representation.piExternalTensor (fun i ↦ (M i).ρ) (p.compact g) v) =
      Representation.piExternalTensor (fun i ↦ (N i).ρ) (p.compact g) (PiTensorProduct.map f v)
    rw [Representation.piExternalTensor_apply, Representation.piExternalTensor_apply,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    congr 2
    funext i
    exact LinearMap.ext fun x ↦ (q i).map_ρ_apply (p.compact g i) x

/-- The tensor product morphism acts factor by factor on pure tensors. -/
@[simp]
theorem tensorHom_tprod (q : ∀ i, (M i).Hom (N i)) (v : ∀ i, V i) :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    p.tensorHom q (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i ↦ q i (v i)) := by
  exact PiTensorProduct.map_tprod (fun i ↦ (q i).toLieModuleHom.toLinearMap) v

/-- A family of isomorphisms induces a bijection on the tensor products. -/
theorem tensorHom_bijective {q : ∀ i, (M i).Hom (N i)} (hq : ∀ i, Function.Bijective (q i)) :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    Function.Bijective (p.tensorHom q) := by
  let e (i : ι) := LinearEquiv.ofBijective (q i).toLieModuleHom.toLinearMap (hq i)
  exact (PiTensorProduct.congr e).bijective

/-- Tensoring identity maps gives the identity map. -/
@[simp]
theorem tensorHom_id (M : ∀ i, GKModule (α i) (V i)) :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    p.tensorHom (fun i ↦ Hom.id (M i)) = Hom.id (p.tensor M) := by
  let := p.isLieAction
  let := p.lieRingModule V
  let := p.lieModule V
  refine Hom.piTensorProduct_ext fun v ↦ ?_
  simp only [tensorHom_tprod, Hom.id_apply]

variable {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, LieRingModule (𝔤 i) (U i)] [∀ i, LieModule k (𝔤 i) (U i)]
  {P : ∀ i, GKModule (α i) (U i)}

/-- Composition of tensor product maps is computed on the local factors. -/
@[simp]
theorem tensorHom_comp (r : ∀ i, (N i).Hom (P i)) (q : ∀ i, (M i).Hom (N i)) :
    letI := p.isLieAction
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    letI := p.lieRingModule U
    letI := p.lieModule U
    (p.tensorHom r).comp (p.tensorHom q) = p.tensorHom (fun i ↦ (r i).comp (q i)) := by
  let := p.isLieAction
  let := p.lieRingModule V
  let := p.lieModule V
  let := p.lieRingModule W
  let := p.lieModule W
  let := p.lieRingModule U
  let := p.lieModule U
  refine Hom.piTensorProduct_ext fun v ↦ ?_
  simp only [tensorHom_tprod, Hom.comp_apply]

end ProductEquiv

end TauCeti.GKModule
