/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import TauCeti.RepresentationTheory.Langlands.Association

/-!
# Buzzard–Gee, Conjecture 3.2.1

[The paper, §3.2](https://arxiv.org/abs/1009.0785).
This file states the conjecture as a proposition. It does not assert it.
Here L presents the pinned dual group and its Galois action. The data d
choose coordinates, integral structure and maximal compact subgroups for G.
The representation π includes its occurrence in automorphic forms.
Frobenius is geometric and the cyclotomic character has Hodge–Tate weight +1.
-/

open TauCeti TauCeti.LanglandsDual TauCeti.AdelicPoints

namespace LanglandsConjectures

/-- A Galois representation associated to each L-algebraic automorphic representation. -/
def LAlgebraicReciprocity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : ReductiveCommHopfAlgCat.{0} F}
    (L : Presentation.{0, 0, 0, 0} G) {d : AutomorphicData F G.obj.obj}
    (π : AutomorphicRepresentation.{0, 0} d),
    π.IsLAlgebraic → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p),
      ∃ ρ : L.Parameter (PadicAlgCl p), L.IsAssociated π ι ρ

end LanglandsConjectures

#print axioms LanglandsConjectures.LAlgebraicReciprocity
