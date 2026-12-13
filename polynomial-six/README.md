# Polynomial width for 6-blocking partitions

A connected partition is **6-blocking** when every path meeting each part at most once has at most six edges. The width counts vertices in the largest part.

This [Lax Lean Archive](https://laxarchive.org/) project formalizes Theorem 1 of the [proof note](paper/main.tex). The [main proofs](proofs/Lax420267Proofs/Results.lean) establish the following statements.

| Statement | Lean proof | Conclusion |
| --- | --- | --- |
| [Bounded layered treewidth](concepts/Lax420267/Treewidth.lean) | `treewidthChecked` | Explicit width bound for positive layered treewidth and degree bounds |
| [Planar graphs](concepts/Lax420267/Planar.lean) | `mainChecked` | Width at most $10^{33}(\Delta+1)^{27}$ for the actual maximum degree, including zero |
| [Joint estimate](concepts/Lax420267/Growth.lean) | `combinedChecked` | One positive function satisfies the partition guarantee, the polynomial bound and $O(\Delta^{26}(\log_2\Delta)^4)$ growth |

## Scope of verification

The [graph definitions](concepts/Lax420267/Graphs.lean) use a map from each vertex to its entire part. The planar statement uses mathlib paths and connectivity of induced subgraphs. [Planarity](concepts/Lax420267/Sphere.lean) means that the graph embeds as a subgraph of the one-skeleton of a finite combinatorial sphere triangulation. The development does not establish equivalence with a Euclidean drawing or a forbidden-minor criterion.

The proof reuses the structural lemmas from the version 2 six-blocking development. It derives a common layered transversal bound from either tree decompositions or sphere triangulations. The formal argument uses balanced separations and intermediate constants that differ from the note. It proves the final bounds in Theorem 1 without formalizing each intermediate lemma as written.

The [structural module](proofs/Lax420267Proofs/Structural.lean) contains the reused definitions and lemmas. [Local](proofs/Lax420267Proofs/Local.lean) and [Cut](proofs/Lax420267Proofs/Cut.lean) control the number of vertices passed to a recursive call. [Stages](proofs/Lax420267Proofs/Stages.lean), [Arms](proofs/Lax420267Proofs/Arms.lean) and [Band](proofs/Lax420267Proofs/Band.lean) exclude a clean path of seven edges. [Finish](proofs/Lax420267Proofs/Finish.lean) lifts the partition from the contracted graph. [Numbers](proofs/Lax420267Proofs/Numbers.lean) and [Growth](proofs/Lax420267Proofs/Growth.lean) prove the estimates.

## Reproduce the checks

This submission uses Lean 4.33.0 and the mathlib revision in [manifest.yaml](manifest.yaml). Follow the [Lax setup guide](https://laxarchive.org/contributing.html). Run the following in this folder inside a Git checkout with at least one commit. A TeX Live installation with latexmk and pdfLaTeX enables the paper preview.

```sh
lax build . --replay
lax serve .
```

The declarations marked `axiom` in the concepts package are the statements that Lax asks the proofs package to discharge. The three final proof terms use only `propext`, `Classical.choice` and `Quot.sound`. The two packages build against the same mathlib revision.

## Attribution and license

The formalization credit is in the manifest. The source adapts the Apache-2.0 project *Polynomial width for 6-blocking partitions* to Lax. The adaptation separates the public definitions and statements from the proofs, changes namespaces, omits unrelated earlier results and adds links to the paper. See [LICENSE](LICENSE).
