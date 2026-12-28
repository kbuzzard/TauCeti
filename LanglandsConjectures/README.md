# Buzzard–Gee 3.2.1 in Lean

[Read the statement](LAlgebraicReciprocity.lean#L25-L29) · [See the three conditions](../TauCeti/RepresentationTheory/Langlands/Association.lean#L109) · [Paper, p. 18](https://arxiv.org/pdf/1009.0785#page=18) · [Accepted roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/dd73d8e12cef498e77ae4a56b107ae70dd831067/TauCetiRoadmap/GaloisParametersForLAlgebraicRepresentations/README.md)

**Review snapshot, 28 December 2026.** This branch defines a proposition. It gives no proof of the conjecture and introduces no axiom asserting it. It includes unmerged work. The goal is to state this in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) using definitions from an audited release of Tau Ceti `main`.

Given an L-algebraic automorphic representation π of a connected reductive group G over a number field F, a prime p and a field isomorphism ι from ℂ to ℚ̄ₚ, there should be a continuous Galois representation ρ into the L-group associated to π. Its projection is the identity. The **same** ρ must satisfy the conditions away from p, above p and at real places.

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

The build target is just the import of the statement. Open the checkout in VS Code with the Lean extension and follow `IsAssociated`. The final command checks the proposition, imports the proof bodies and prints its axioms.

```text
'LanglandsConjectures.LAlgebraicReciprocity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This checks the formal dependency chain. Whether it expresses the intended mathematics is the question for review.

## Where to look

| Input or condition | Lean definitions |
| --- | --- |
| Absolute datum and pinned dual | [AbsoluteRootData](../TauCeti/Algebra/AlgebraicGroup/LanglandsDual/AbsoluteRootData.lean#L108) and [Presentation](../TauCeti/Algebra/AlgebraicGroup/LanglandsDual/DualGroup.lean#L37) |
| L-group and continuous section | [LGroup](../TauCeti/Algebra/AlgebraicGroup/LanglandsDual/LGroup.lean#L41) and [Parameter](../TauCeti/RepresentationTheory/Langlands/Parameter.lean#L38) |
| Automorphic input | [Auxiliary choices](../TauCeti/NumberTheory/NumberField/Global/AdelicPoints/AutomorphicData.lean#L41), [AutomorphicRepresentation](../TauCeti/RepresentationTheory/Automorphic/AdelicPoints.lean#L49) and [FactoredRepresentation](../TauCeti/RepresentationTheory/Automorphic/Factored.lean#L60) |
| Infinitesimal character | [IsLAlgebraic](../TauCeti/RepresentationTheory/Automorphic/LAlgebraic.lean#L68) |
| Almost all finite places away from p | [Satake parameter](../TauCeti/RepresentationTheory/Satake/Parameter.lean#L127), [Weil comparison](../TauCeti/RepresentationTheory/Langlands/UnramifiedComparison.lean#L102) and [MatchesAway](../TauCeti/RepresentationTheory/Langlands/UnramifiedComparison.lean#L213) |
| Every place above p | [MatchesAbovePrime](../TauCeti/RepresentationTheory/Langlands/AbovePrime.lean#L67) and [de Rham condition and labelled cocharacter classes](../TauCeti/RepresentationTheory/Langlands/HodgeTate.lean#L68) |
| Real places | [Packet membership](../TauCeti/RepresentationTheory/Langlands/RealPacket.lean#L426) and [MatchesRealPlaces](../TauCeti/RepresentationTheory/Langlands/Association.lean#L54) |
| One finite exceptional set | [Equivalent formulation](../TauCeti/RepresentationTheory/Langlands/Association.lean#L168) |

## Questions for an adversarial review

* Can the fields of `Presentation` or `AutomorphicData` exclude a group or a representation in the paper? A universal statement over an empty type would miss that case. In particular, check nonsplit groups and disconnected groups of real points.
* Does the occurrence predicate allow the required subquotients, including noncuspidal representations? Can one supply incompatible local factors or lose one of the two embeddings at a complex place?
* Do the finite conditions use the right Satake normalization, geometric Frobenius and conjugacy group? Can the exceptional set hide more than finitely many places?
* Above p, compare the labels with corrected Remark 3.2.3. The cyclotomic character has weight +1. The condition compares conjugacy classes of cocharacters, including for groups where a list of eigenvalues in one representation would lose information.
* At a real place, check whether the packet and sign determine the intended conjugacy class of complex conjugation. Could an unrelated real parameter pass?
* Check the quantifiers over data, choices and representations against the paper. A concrete counterexample to the formalization, in either direction, would be particularly valuable.

Please record the commit from `git rev-parse HEAD`, the declaration and line, the passage of the paper, and the mathematical discrepancy. Send findings to the person coordinating the review. Keep experiments local. Every remaining definition already has a draft. Please coordinate with Kevin Buzzard before authoring any code for this project.

## Provenance

The [base revision](https://github.com/TauCetiProject/TauCeti/commit/5b28ce2a597986ba2964ae5659d68f0337669ba4) is from Tau Ceti `main`. The first [integration commit](https://github.com/kbuzzard/TauCeti/commit/fca83ffa59163b13b6bbb85ba808761193980a5a) changes 194 library files in the import closure of the statement. The [next commit](https://github.com/kbuzzard/TauCeti/commit/16aa5399b32e2fa0fd05019b12fb447bf02ec408) carries 25 related library changes from the same build, including updates to other users of the changed APIs. The proposition `LanglandsConjectures.LAlgebraicReciprocity` is a separate consumer in `LanglandsConjectures/`. This branch is for review only. Individual changes go upstream separately after their prerequisites land.
