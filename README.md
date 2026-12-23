# Long directed cycles in oriented graphs of large minimum semidegree

**Frederic Folz · Altifina Discovery Lab**

Research draft · 17 December 2026 · 39 pages

[Read the paper](manuscript/jackson.pdf) · [LaTeX source](manuscript/jackson.tex) · [Complete Lean proof](lean/README.md) · [Citation](CITATION.cff)

Arrange $2d+1$ vertices in a circle. Draw an arrow from each vertex to each of the next $d$ vertices. Every vertex now has $d$ arrows coming in and $d$ going out. The circle itself is a directed cycle through all $2d+1$ vertices.

Now take any number of copies and identify one vertex from each copy to make a single shared vertex. Every vertex can still reach every other one. A simple directed cycle stays in one copy, since moving between copies and back would require visiting the shared vertex twice. So even in a very large graph these degree conditions cannot guarantee a cycle longer than $2d+1$.

## The result

[Jackson's conjecture](https://doi.org/10.1002/jgt.3190050204) asks whether those same lower bounds on the two degrees always guarantee a cycle on at least $2d+1$ vertices in a finite strongly connected oriented graph. An oriented graph has no loops, repeated arcs or pairs of opposite arcs.

**Theorem 1 in the draft.** For every sufficiently large integer $d$, every strongly connected oriented graph in which each vertex has at least $d$ incoming and at least $d$ outgoing arcs contains a directed cycle on at least $2d+1$ vertices.

**The Lean formalization covers the full 39-page manuscript.** The [proof map](lean/README.md) follows all six sections, including the sharpness examples, the auxiliary results in their general forms and the proof of Theorem 1. It links all 19 numbered items and 23 numbered displays to the Lean sources. The conjecture for all positive degrees remains open.

See the [main theorem](lean/Jackson.lean) for the graph hypotheses and cycle bound, and the [verification record](lean/VERIFICATION.md) for the build, axiom audit and kernel replay.

## Reading the proof

Start with Section 2 on pages 5–10. It states the four ingredients and shows how they fit together. One path records every vertex outside a chosen region that sends an arc into it. The last such vertex has only one possible point of entry. Removing that point saves one unit of degree everywhere else. This is the unit that makes the final cycle longer than the upper bound derived from a hypothetical counterexample.

| Section | Pages | Main idea |
| --- | --- | --- |
| [2. The deduction](manuscript/descent.tex) | 5–10 | Find the unique last entry and two ways into a large set. |
| [3. Reduction to paths](manuscript/target.tex) | 10–16 | Count both ends of a deleted path on a circle. |
| [4. Successors on a path](manuscript/groups.tex) | 17–26 | Find groups that allow long paths with prescribed endpoints. |
| [5. Paths from a root](manuscript/rooted.tex) | 26–34 | Use short returns to account for missing incoming arcs. The [second part](manuscript/exits.tex) traces the first and last losses. |
| [6. Closing the cycle](manuscript/packing.tex) | 35–39 | Extend disjoint paths and join them into one cycle. |

## Building the PDF

Use a TeX installation with pdfLaTeX, Latin Modern and TikZ. From the repository root, run

```sh
cd manuscript
pdflatex -halt-on-error jackson.tex
pdflatex -halt-on-error jackson.tex
pdflatex -halt-on-error jackson.tex
```

The figures are drawn in LaTeX. The bibliography is included in `jackson.tex`. The additional passes resolve the references and table of contents.
