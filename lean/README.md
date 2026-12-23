# Lean proof of Theorem 1

[Jackson.lean](Jackson.lean) proves Theorem 1 of the [manuscript](../manuscript/jackson.pdf). For all sufficiently large $d$, every finite nonempty strongly connected oriented graph with indegree and outdegree at least $d$ at each vertex contains a directed cycle on at least $2d+1$ vertices. The same threshold works for every graph order. The proof gives no numerical threshold and leaves the conjecture for all positive degrees open.

## Check the proof

From the repository root, with Lean and Lake available through elan, run

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v --fresh Jackson
```

The [toolchain](lean-toolchain) selects Lean 4.34.1. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The cache command downloads prebuilt dependencies and can be skipped if you prefer to build them locally.

[Audit.lean](Audit.lean) prints both theorem statements and their axiom dependencies. Each proof uses only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the declarations and their imports in a fresh Lean kernel environment.

## Read the formalization

Start with `Jackson.jackson_finite` in [Jackson.lean](Jackson.lean) to see all graph hypotheses explicitly. A cycle is a list of distinct vertices with an arc between each consecutive pair and an arc from the last vertex back to the first. Its length counts each vertex once.

The underlying theorem, `Jackson.jackson_large`, works on a finite set of vertices in an arbitrary type. [Basic.lean](Jackson/Basic.lean) defines paths and cycles, and [Statement.lean](Jackson/Statement.lean) gives the quantifiers and degree conditions.

| Manuscript | Lean proof |
| --- | --- |
| §2. The deduction | [Descent](Jackson/Descent.lean), [Core](Jackson/Core.lean), [Exterior](Jackson/Exterior.lean), [Conclusion](Jackson/Conclusion.lean) |
| §3. Reduction to paths | [Exchange](Jackson/Exchange.lean) |
| §4. Successors on a path | [Departure](Jackson/SubstitutionLeave.lean), [Search](Jackson/Search.lean), [Groups](Jackson/CompleteGroups.lean) |
| §5. Paths from a root | [Rooted comparison](Jackson/RootedProfile.lean), [Prescribed paths](Jackson/Prescribe.lean), [Two disjoint paths](Jackson/TwoPaths.lean), [Contradiction](Jackson/RootedFinish.lean) |
| §6. Closing the cycle | [Packing](Jackson/Packing.lean), [Joining](Jackson/JoinProfile.lean), [Final cycle](Jackson/Finish.lean) |

The final step in [Jackson.lean](Jackson.lean) supplies the three inputs of `of_remaining_inputs` with the proofs `successor_search`, `complete_groups` and `exclude_rooted`. Some intermediate statements use only the generality needed for Theorem 1. For example, [Groups.lean](Jackson/Groups.lean) allows the removal of one group followed by the groups of up to four exceptional vertices. The separate sharpness examples are outside the formalization.
