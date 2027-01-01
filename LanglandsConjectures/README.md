# Algebraic reciprocity for number fields

[Read the statement](LAlgebraicReciprocity.lean#L25-L30) · [See the three conditions](../TauCeti/RepresentationTheory/Langlands/Association.lean#L109) · [Paper, p. 18](https://arxiv.org/pdf/1009.0785#page=18) · [Accepted roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/ade921ca805c5ce9b94133ba8b2584e0818add60/TauCetiRoadmap/GaloisParametersForLAlgebraicRepresentations/README.md)

**All the definitions for this statement are written. We need [reviews of the open Tau Ceti pull requests](https://kbuzzard.github.io/TauCeti/#worker).** Please review existing PRs only.

This branch states Buzzard–Gee Conjecture 3.2.1 as a proposition in Lean. The conjecture remains open. The branch includes unmerged definitions. Once those definitions are on Tau Ceti `main`, the statement can go into [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).

Given an L-algebraic automorphic representation π of a connected reductive group G over a number field F, a prime p and a field isomorphism ι from ℂ to ℚ̄ₚ, there should be a continuous Galois representation ρ into the L-group of G such that ρ is associated to π. The projection of ρ to the Galois group is the identity. The **same** ρ must satisfy the conditions away from p, above p and at real places.

## Run the check

With Git and [elan](https://github.com/leanprover/elan) installed, run the following in a fresh directory. The repository pins Lean 4.38.0-rc2. The first build requires network access and considerable disk space and can take some time.

```bash
git clone --branch bg321 --single-branch --depth 1 https://github.com/kbuzzard/TauCeti.git TauCeti-Langlands
cd TauCeti-Langlands
git rev-parse HEAD
lake exe cache get
lake build TauCeti.RepresentationTheory.Langlands.Association
lake env lean LanglandsConjectures/LAlgebraicReciprocity.lean
```

The build target is just the import of the statement. Open the checkout in VS Code with the Lean extension and follow `IsAssociated`. The final command checks the proposition and prints its axioms.

```text
'LanglandsConjectures.LAlgebraicReciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This checks the formal dependency chain. Whether it expresses the intended mathematics is the question for review.

## Where to look

| Input or condition | Lean definitions |
| --- | --- |
| Absolute datum and pinned dual | [AbsoluteRootData](../TauCeti/Algebra/AlgebraicGroup/Reductive/AbsoluteRootData/Geometric.lean#L86) and [Presentation](../TauCeti/Algebra/AlgebraicGroup/LanglandsDual/DualGroup.lean#L46) |
| L-group and continuous section | [LGroup](../TauCeti/Algebra/AlgebraicGroup/LanglandsDual/LGroup.lean#L41) and [Parameter](../TauCeti/RepresentationTheory/Langlands/Parameter.lean#L38) |
| Automorphic input | [Auxiliary choices](../TauCeti/NumberTheory/NumberField/Global/AdelicPoints/Automorphic/Data.lean#L41), [AutomorphicRepresentation](../TauCeti/RepresentationTheory/Automorphic/AdelicPoints.lean#L49) and [FactoredRepresentation](../TauCeti/RepresentationTheory/Automorphic/Factored.lean#L60) |
| Infinitesimal character | [IsLAlgebraic](../TauCeti/RepresentationTheory/Automorphic/LAlgebraic.lean#L68) |
| Almost all finite places away from p | [Satake parameter](../TauCeti/RepresentationTheory/Satake/Parameter.lean#L129), [Weil comparison](../TauCeti/RepresentationTheory/Langlands/UnramifiedComparison.lean#L102) and [MatchesAway](../TauCeti/RepresentationTheory/Langlands/UnramifiedComparison.lean#L213) |
| Every place above p | [MatchesAbovePrime](../TauCeti/RepresentationTheory/Langlands/AbovePrime.lean#L67) and [de Rham condition and labelled cocharacter classes](../TauCeti/RepresentationTheory/Langlands/HodgeTate.lean#L71) |
| Real places | [Packet membership](../TauCeti/RepresentationTheory/Langlands/RealPacket.lean#L428) and [MatchesRealPlaces](../TauCeti/RepresentationTheory/Langlands/Association.lean#L54) |
| One finite exceptional set | [Equivalent formulation](../TauCeti/RepresentationTheory/Langlands/Association.lean#L168) |

## Checks for reviewers

* Can the fields of `Presentation` or `AutomorphicData` exclude a group or a representation in the paper? A universal statement over an empty type would miss that case. In particular, check nonsplit groups and disconnected groups of real points.
* Does the occurrence predicate allow the required subquotients, including noncuspidal representations? Can one supply incompatible local factors or lose one of the two embeddings at a complex place?
* Do the finite conditions use the right Satake normalization, geometric Frobenius and conjugacy group? Can the exceptional set hide more than finitely many places?
* Above p, compare the labels with corrected Remark 3.2.3. The cyclotomic character has weight +1. The condition compares conjugacy classes of cocharacters, including for groups where a list of eigenvalues in one representation would lose information.
* At a real place, check whether the packet and sign determine the intended conjugacy class of complex conjugation. Could an unrelated real parameter pass?
* Check the quantifiers over data, choices and representations against the paper. A concrete counterexample to the formalization, in either direction, would be particularly valuable.

The [reciprocity PR tracker](https://kbuzzard.github.io/TauCeti/#tracker) lists each change and its dependencies. Please keep experiments local. Do not submit the integration branch as a pull request.

## Provenance

This snapshot combines [Tau Ceti `main` at 27ba1c4f01c2](https://github.com/TauCetiProject/TauCeti/commit/27ba1c4f01c2a84d4bc04dd21a7fd3d6e0176c4d) with 146 additions and edits under `TauCeti/`. These include changes to other modules that use the updated definitions. The proposition lives separately in `LanglandsConjectures/` and imports a single module. Individual changes go upstream after their prerequisites land.
