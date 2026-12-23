# Long directed cycles in oriented graphs of large minimum semidegree

This Lean package covers the [39-page manuscript of 17 December 2026](https://github.com/Altifina-Dev/jackson-long-cycles/blob/7cbdbae74ac5cc5302a8275e1334b4b803e92e34/manuscript/jackson.pdf). The source map below covers all six sections, the examples and the 19 numbered items, including Definition 13.

**Theorem 1.** There is an integer threshold such that every finite nonempty strongly connected oriented graph with indegree and outdegree at least \(d\) at every vertex, for \(d\) at or above that threshold, contains a directed cycle on at least \(2d+1\) distinct vertices. The same threshold works for every graph order. The proof gives no numerical threshold and leaves the every-degree problem open.

In [Jackson.lean](Jackson.lean), `Jackson.jackson_large` uses a finite set of vertices in any ambient type. The statement `Jackson.jackson_finite` spells out the degree filters, reachability and cycle on an entire finite type. The arc relation on that type is decidable, for which a classical instance suffices. Paths and cycles count vertices. Singletons are allowed as paths.

The proof in [Paper39](Jackson/Paper39.lean) first chooses a minimum over the two classes of charged graphs. It then fixes the graph and its charges and minimizes over actual paths from the added source. If \(k=d-1\) and the score is \(M\), the surviving region has a cycle ceiling of \(2k-M\). Its reversal has minimum outdegree at least \(k-M+1\). The packing produces a cycle of order at least \(2k-M+1\) with the same \(M\).

## Reproduce the checks

Use the pinned [Lean toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [dependency manifest](lake-manifest.json). From this directory run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v --fresh Jackson
```

The first command can save time by fetching prebuilt Mathlib dependencies. The build needs no previous Jackson build products. [Audit.lean](Audit.lean) prints selected statements and axiom dependencies, then inspects every theorem declaration in every imported Jackson module. This includes the general results proved separately from the main theorem. The last command asks the Lean kernel to replay the root module and all its imports from an empty environment. It uses the same kernel as the compiler. [check.py](check.py) is an optional incremental development helper.

## Section 1

[Basic](Jackson/Basic.lean) and [Conventions](Jackson/Conventions.lean) give paths, cycles, degrees, circumference, ancestors and reversal. [Access](Jackson/Access.lean) finds a source among the ancestors. [Departure](Jackson/Departure.lean) supplies the last-departure suffix. [ExactMenger](Jackson/ExactMenger.lean) proves both directed vertex versions of Menger’s theorem. The endpoint sets may overlap. Each common vertex gives a singleton path, and cuts may delete endpoints. The terminal version excludes the two endpoints from the cut.

[Example](Jackson/Example.lean) proves the cyclic regular tournament construction, the exact degrees after identifying one vertex across copies, and the confinement of each simple cycle to one copy. `Sharpness.sharp_unbounded` allows arbitrary order relative to the degree. `Sharpness.long_path` gives the path on \(4d+1\) vertices through two copies.

The introduction cites Jackson’s earlier path theorem and the dense regular cycle partition theorem of Lo, Patel and Yıldız for context. Their external proofs are outside the manuscript. `longCycle_of_cycle_cover` proves the averaging implication from the stated size bound on a cover. Neither citation is an axiom or a dependency of Theorem 1.

## Numbered items

Names are abbreviated within `Jackson` and its subnamespaces. The main deduction uses finite estimates where they suffice. The more general statements, including the subsequence and deletion conclusions, are also proved and imported by the root.

| Item | Formal statement and proof |
| --- | --- |
| 1 | [`paper39`](Jackson/Paper39.lean) proves the uniform bound. [`jackson_finite`](Jackson.lean) expands the graph conventions. |
| 2 | [`source_minimum`](Jackson/ExactDescentSource.lean) encodes the extra source explicitly. [`Qualifies.lemma2`](Jackson/ExactDescent.lean) gives the unique child, saved degree and score bounds. [`uniform_errors`](Jackson/ExactDescentProof.lean) provides the common sublinear allowance. |
| 3 | [`Qualifies.access`, `Qualifies.roots` and `reversed`](Jackson/ExactDescent.lean) give the one outside sender, the two roots and the reversed region. |
| 4 | [`exists_two_entrances`](Jackson/Entrance.lean) removes at most one group and obtains two first contacts with distinct labels. |
| 5 | [`Qualifies.exterior`](Jackson/ExactDescentExterior.lean) bounds cycles outside the remaining groups and the interiors of the two approaches. [`prepare`](Jackson/ExactDescentProof.lean) carries the bound into packing. |
| 6 | [`proposition6`](Jackson/Paper39.lean) returns the minimizing graph and the target, including the unrestricted last vertex at maximum charge. |
| 7 | [`TwoClassMinimum.ancestors_bound` and `closed`](Jackson/ExactTarget.lean) use the global minimum. [Weak components and regular equality](Jackson/ExactTargetComponents.lean) supply the component conclusions. |
| 8 | [`LocalDeletion.gaps`, `increased_test` and `charged`](Jackson/ExactTargetGaps.lean) use just the three prohibited extensions. |
| 9 | [`LocalDeletion.opening`](Jackson/ExactTargetOpening.lean) gives the original charges, contacts and maximality conclusion. |
| 10 | [`TwoClassMinimum.first_impossible`](Jackson/ExactTarget.lean) excludes a graph of the first class at minimum order. |
| 11 | [`lemma11`](Jackson/ExactSearch.lean) gives the immediate successors and both directions of the long path estimate, for real tolerances. |
| 12 | [`lemma12`](Jackson/ExactSearch.lean) handles prescribed ends and both strict escape bounds. [Adaptive selection](Jackson/ExactSearchWeights.lean) and [ordered substitution](Jackson/SubstitutionGrid.lean) provide the auxiliary arguments. |
| 13 | [`DegreeGroups`](Jackson/DegreeGroups.lean) expresses the uniform finite tests. Along a sequence the error is sublinear. In the mixed case a fixed positive multiple of the singleton count bounds the degree. [`sublinear_iff`](Jackson/Asymptotics.lean) relates the integer tests to real little-o. |
| 14 | [`lemma14`](Jackson/ExactJoinLimit.lean) allows arbitrary matching, additional disjoint paths and a formal internal step. [`DegreeGroups.join_cut`](Jackson/ExactJoin.lean) returns a path using genuine arcs on exactly the required vertices. |
| 15 | [`proposition15`](Jackson/ExactGroups.lean) selects a strictly increasing subsequence with a fixed alternative and uniform sublinear error. [`proposition15_eventually`](Jackson/ExactLimits.lean) and [`proposition15_paths`](Jackson/ExactPaths.lean) allow arbitrary sublinear group deletions. They give a spanning cycle, both prescribed path conclusions and parents in linearly many distinct groups. |
| 16 | [`lemma16`](Jackson/ExactRooted.lean) supplies a common error for all smaller degrees, independently of the graph and root. |
| 17 | [`lemma17`](Jackson/ExactRootedExits.lean) covers every eligible choice of the source, cycle, minimizer and path through the indicated positions. It also gives the long path to an exit sending into the remainder. |
| 18 | [`proposition18`](Jackson/ExactPacking.lean) and [`proposition18_eventually`](Jackson/ExactLimits.lean) permit coincident roots and a two-sided initial order error. They discard at most two contact groups and recover the exact cycle bound. |
| 19 | [`lemma19_explicit`](Jackson/ExactRows.lean) starts with disjoint paths and preserves their starts while increasing the support by one vertex. [`lemma19_eventually`](Jackson/ExactLimits.lean) gives the uniform bound. `Packing.valid_iff_paths` connects the path and predecessor descriptions. |

## Numbered displays

| Displays | Where the corresponding argument is checked |
| --- | --- |
| (1)–(2) | [Prefix test and reversal](Jackson/ExactDescent.lean), with the cycle ceiling in [Core](Jackson/Core.lean). |
| (3)–(6) | [Charged paths](Jackson/Minimum.lean), [circle sets and shifts](Jackson/Circle.lean), [equality intervals](Jackson/Opening.lean) and [the reserve](Jackson/Reserve.lean). |
| (7)–(8) | [The successor target and union estimate](Jackson/ExactSearch.lean). |
| (9)–(11) | [Minimality, accumulated error and the loss estimate](Jackson/ExactSearchEstimates.lean). |
| (12)–(15) | [Auxiliary minimum](Jackson/Rooted.lean), [restoring a parent](Jackson/RootedRestore.lean), [small exterior boundary](Jackson/RootedSource.lean) and [exact degrees](Jackson/RootedExact.lean). |
| (16)–(18) | [Last listed sender](Jackson/RootedList.lean), [the source degree bound](Jackson/RootedBlock.lean) and [the allowed residual degrees](Jackson/RootedRemain.lean). |
| (19)–(20) | [Prefix and first and last loss positions](Jackson/ExactRootedLoss.lean). |
| (21)–(22) | [The exterior count and prescribed return](Jackson/ExactRootedReturn.lean), including the order of the prescribed segment. |
| (23) | [The trapped packing and its witnesses](Jackson/Moves.lean), followed by [the overlap argument](Jackson/Packing.lean) and [the final joins](Jackson/Finish.lean). |

The grid argument in §4 has two counting proofs. [SubstitutionGrid](Jackson/SubstitutionGrid.lean) constructs the grid used by the search from translated ordered samples. The fixed-size subset argument in the text is also supplied. [ExactGridSubsets](Jackson/ExactGridSubsets.lean) counts bad samples without replacement, [ExactGridCycles](Jackson/ExactGridCycles.lean) bounds the number of ordered cycle tuples from below, and [ExactGridClasses](Jackson/ExactGridClasses.lean) proves the bounds on discarded tuples and translation classes. The latter bounds are squared to avoid fractional powers. [ExactGrid](Jackson/ExactGrid.lean) gives the translated grid, the three-column example and the first return to column one.

## Scope of verification

The source is the [seven TeX files](https://github.com/Altifina-Dev/jackson-long-cycles/tree/7cbdbae74ac5cc5302a8275e1334b4b803e92e34/manuscript) for the 39-page paper. The PDF has SHA-256 `78cc96e45c383af443dc375b50a31876f41aa922c18bddde60c11a6e8fba11af`. The prose, figures and bibliography remain in the manuscript. Lean checks the mathematical arguments. Some local choices of constants, counting arguments and encodings of paths differ from those in the text.

The toolchain is Lean 4.34.1. The Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. The [verification record](VERIFICATION.md) distinguishes the build, axiom audit and kernel replay from the independent internal review of mathematical scope. Independent human verification remains outstanding.
