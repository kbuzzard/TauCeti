# Stating reciprocity and functoriality for global fields
<!-- tauceti-targets:v1 -->
Start with the named section only. Check current main, both forges, active claims and open PRs before writing any code. Reuse the existing declarations. If the result is covered, claimed, or blocked by an unmerged prerequisite, stop. Do not switch targets. Keep to one topic per PR against main.
Leave the number-field reciprocity code and its drafts to the existing authors. Do not add any conjecture to Tau Ceti.

## ModularityAndLanglandsExtensions
- [ ] `global-langlands-finite-galois-frobenius` — ModularityAndLanglandsExtensions/README.md §5.2, Galois forms. Specialize LHom.map_mapConjClass_atPlace to a finite Galois extension L/F of number fields and a place v unramified in L. Show that the local class map for an inflated L-homomorphism agrees on the arithmetic Frobenius coset with the finite Galois class map. Use the actual restriction to Gal(L/F), account for the Frobenius element at a chosen prime above v, and reuse the unramified inertia results. Do not repeat the abstract descent lemmas.

## LanglandsOverFunctionFields
- [ ] `global-langlands-inertia-fixed-field` — LanglandsOverFunctionFields/README.md §1.2, inertia in finite extensions. For a finite Galois extension M/F of global function fields and a place v unramified in M, show that the image of local inertia under localWeilMap fixes M pointwise, so it lies in the subgroup for M. Use the existing map for the completion and the restriction to Gal(M/F). Treat one unramified place. Do not rebuild the Weil groups or the degree formula.
