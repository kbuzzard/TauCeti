# Stating reciprocity and functoriality for global fields
<!-- tauceti-targets:v1 -->
Start with the named section only. Check current main, both forges, active claims and open PRs before writing any code. Reuse the existing declarations. If the result is covered, claimed, or blocked by an unmerged prerequisite, stop. Do not switch targets. Keep to one topic per PR against main.
Leave the number-field reciprocity code and its drafts to the existing authors. Do not add any conjecture to Tau Ceti.

## ModularityAndLanglandsExtensions
- [ ] `global-langlands-frobenius-classes` — ModularityAndLanglandsExtensions/README.md §5.2, restriction to a place. Show that an unramified admissible L-homomorphism, with inertia acting trivially on both dual groups, induces a well-defined map on semisimple dual-group conjugacy classes over arithmetic Frobenius, compatible with composition. Reuse LGroup.IsUnramifiedOn.descend and the existing LHom conjugacy-class results. Check for an existing composite result first. Do not rebuild Satake parameters.

## LanglandsOverFunctionFields
- [ ] `global-langlands-local-weil` — LanglandsOverFunctionFields/README.md §1.2, local Weil maps. For a chosen embedding of closures at a place v, restrict the map of absolute Galois groups to a continuous map from the local Weil group into the global Weil group of the function field. Prove the degree formula of §1.2, accounting for the local arithmetic sign. Use TauCeti.WeilGroup and TauCeti.ClassFieldTheory.WeilGroup. Do not redefine either group.
