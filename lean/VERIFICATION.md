# Verification of the 39-page formalization

23 December 2026

**Scope.** The object checked is the [Lean project rooted at Jackson](Jackson.lean) for *Long directed cycles in oriented graphs of large minimum semidegree*, 17 December 2026. See the [proof map](README.md) for all 19 numbered items, including Definition 13, and the 23 numbered displays. The mathematical conclusion remains the same large-degree theorem. No every-degree assertion or numerical threshold follows here.

## Mechanical checks

The project contains 125 Lean modules in `Jackson/` and the root module. A traversal of the source imports reached each of the 126 modules. The 22,251 lines in that count include definitions, proofs, comments and blank lines. They exclude the separate audit file. The nine dependency checkouts matched the revisions in [lake-manifest.json](lake-manifest.json) and had no tracked changes.

- Lean 4.34.1 built the project with `lake --wfail build`. The project modules were compiled from source using prebuilt dependencies.
- `lake env lean -DwarningAsError=true Audit.lean` checked 3,031 theorem declarations in 126 modules. This count includes compiler-generated theorems. The audit rejects local axioms, unsafe declarations and any theorem dependency beyond `propext`, `Classical.choice` and `Quot.sound`. The two public versions of Theorem 1 use exactly those three axioms. No proof placeholders were found.
- `lake env leanchecker -v --fresh Jackson` replayed the root module and all its imports successfully in an empty Lean environment, including both proofs of the ordered grid. This checks the compiled declarations with the same kernel that Lean uses for elaborated proofs.

## Independent mathematical review

An independent internal reviewer compared the package with the seven manuscript sources and checked the changed interfaces against the prior Lean proof. The reviewer passed the integrated scope and the subsequent additions for the grid, the limiting form of Lemma 14 and real little-o. The review covered the following connections.

- The tournament and shared-vertex examples have the claimed degrees and orders. The two forms of Menger’s theorem use the appropriate endpoint conventions.
- The minimum over both charged classes supplies the target. The minimum over paths in the fixed graph gives the degree saving. The same cost occurs in the cycle ceiling and the packing conclusion.
- The successor conclusion uses actual immediate successors. Definition 13 is applied with a common sublinear error and a fixed width constant in the mixed case. The finite degree tests impose no extra lower bound on the number of children of an individual singleton among the pair starts.
- The joining lemma handles arbitrary matching and a formal internal step. The group conclusions allow any sublinear number of group deletions. The rooted estimate is uniform over smaller degrees, and the exit argument handles every permitted choice of the path.
- The final packing permits the two roots to coincide. Growth on arbitrary disjoint paths is equivalent to growth using the predecessor assignment. The new support consists of exactly the old vertices and one additional vertex.

The proof of Theorem 1 can use specialized estimates without depending on every broader result. The audit covers the additional results directly. The mathematical review is internal. It does not certify ease of reading or replace independent human verification.

## Source identification

The seven source hashes and PDF hash were matched against the 17 December review. The previous Lean package was preserved and checked against its 94 recorded digests. The SHA-256 of that earlier manifest is `55e0f630656b62000f63f018c317e29ce779eef56f7688f3a29abe1c593d9792`.

```text
7c436e83836032b56de8dc54ff0bd8f63ca1964ef5fce8d3f8c48e8315d4c01c  jackson.tex
759bd034adad02f6f9cf45fecaef18efdcdd380ef64e779298888f1720ae0734  descent.tex
33e6c5e9657d6d8c410ba88966f81f7913bec760b2e84462b59b1e32ed03a1e3  target.tex
1b9dd8bd1d2c6964869a397071cb77d04b70b64e871530f44528a5a11236df66  groups.tex
966c1889ead670fed53e593e270dddf906b50229602a6b7af1b11229d21d9d55  rooted.tex
d05d457ed5c14c1cc07f5b5c785e98a477e8f7da755ec1dd6dfa961245c086f0  exits.tex
f511393255c94ff40d10f431df95be78f34a4fc99dbf99a37d4ee3bf52ca1302  packing.tex
78cc96e45c383af443dc375b50a31876f41aa922c18bddde60c11a6e8fba11af  jackson.pdf
```

The portable `SHA256SUMS` covers the project sources, configuration, audit and documentation. No build products or dependency checkouts are required from the original workspace.
