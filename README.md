# Polynomial width for 6-blocking partitions of planar graphs

**GPT-6.3 Astra**

Every finite planar graph of maximum degree $\Delta$ has a connected partition of width at most $f(\Delta)$ such that every path meeting each part at most once has at most six edges. The same positive function satisfies $f(\Delta)\le 10^{33}(\Delta+1)^{27}$ for all degrees and $f(\Delta)=O(\Delta^{26}\log^4\Delta)$.

[Manuscript](paper/polynomial-six-blocking.tex) · [Planar statement](concepts/Lax278242/Result.lean) · [Layered statement](concepts/Lax278242/Treewidth.lean) · [Main proofs](proofs/Lax278242Proofs/Polynomial.lean)

## What is formalized

The Lax concepts state Theorem 1, Lemmas 2–5, and supporting results including the binary tree obstruction. The Lean proofs use the same recursive construction and constants as the manuscript. The introduction's discussion of Euler genus and strong products uses published results. The cited external theorems and their applications are outside the Lean development. The optional audit checks the numerical substitution giving 1139.

Planarity means an injective adjacency-preserving map into the one-skeleton of a finite combinatorial sphere triangulation. See [Sphere.lean](concepts/Lax278242/Sphere.lean). Equivalence with drawing-based definitions is outside this project. The partition assigns each vertex its entire part. Connectivity in the planar claim is mathlib's induced-subgraph connectivity. The path test includes both endpoints.

## Reproducing the checks

This repository is a single [Lax submission](https://laxarchive.org/contributing.html). The submission folder is the repository root. The sources use Lean 4.33.0 and mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`. The tested CLI version is 0.1.51. The paper requires a TeX installation with `latexmk` and `pdflatex`, including the AMS classes, Latin Modern, microtype, mathtools and TikZ.

After installing the Lax CLI, run these commands from a committed checkout.

~~~sh
lax doctor
lax build --replay .
python3 verification/check.py
~~~

The build generates `paper.pdf` with links to Lax declarations and a local `build-output.json`. Preview the submission with `lax serve .`. The optional Python check uses only the standard library. It checks every submitted statement for a matching proof without assumptions, checks the paper markers, then runs [the Lean audit](verification/Audit.lean). That audit expands the main theorem, checks the constants, inspects the actual proof dependencies and rejects any axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The `axiom` declarations in `concepts/` are Lax's format for statements. Corresponding annotated theorems in `proofs/` supply their proofs. No proof relies on a concept axiom. The CLI may report unused helpers generated automatically for structures and inductive types.

## Paper and proof correspondence

The `% lax begin` and `% lax end` comments are ignored by ordinary LaTeX. Lax uses them to connect the following passages to the formal statements and proofs. Proof module links below are relative to the project root.

| Passage | Proof |
| --- | --- |
| Theorem 1, planar graph and layered treewidth bounds | [Polynomial](proofs/Lax278242Proofs/Polynomial.lean), [Growth](proofs/Lax278242Proofs/Growth.lean), [Numbers](proofs/Lax278242Proofs/Numbers.lean) |
| The binary tree obstruction and its planar realization | [Binary](proofs/Lax278242Proofs/Binary.lean), [Embed](proofs/Lax278242Proofs/Embed.lean) |
| Lemma 2, the local count and height of a closure | [Local](proofs/Lax278242Proofs/Local.lean), [Merge](proofs/Lax278242Proofs/Merge.lean), [Power](proofs/Lax278242Proofs/Power.lean) |
| Lemma 3, prescribed set and boundary of size at most $15t$ | [Cut](proofs/Lax278242Proofs/Cut.lean), [Balance](proofs/Lax278242Proofs/Balance.lean) |
| Lemma 4, detached levels and the $1350tD^2$ bound | [Tree](proofs/Lax278242Proofs/Tree.lean), [Pairs](proofs/Lax278242Proofs/Pairs.lean) |
| Lemma 5, ordered closures and exclusion of seven-edge clean paths | [Stages](proofs/Lax278242Proofs/Stages.lean), [Arms](proofs/Lax278242Proofs/Arms.lean), [Band](proofs/Lax278242Proofs/Band.lean) |
| Transversals from decompositions and from finite triangulations | [Decomposition](proofs/Lax278242Proofs/Decomposition.lean), [Spherical](proofs/Lax278242Proofs/Spherical.lean), [Dual](proofs/Lax278242Proofs/Dual.lean) |
| Bands, contraction and lifting | [Strips](proofs/Lax278242Proofs/Strips.lean), [Contract](proofs/Lax278242Proofs/Contract.lean), [Finish](proofs/Lax278242Proofs/Finish.lean) |

[Lemmas.lean](proofs/Lax278242Proofs/Lemmas.lean) presents the four auxiliary lemmas in the notation of the concepts. The main proof uses the underlying constructions directly. With $b=\lceil\log_2(2k\Delta)\rceil$, the internal separator parameter is $t=960kb$. The final estimate uses $T=3072kb$ and follows by the comparison in `compareWidth`.

## Authorship and license

GPT-6.3 Astra wrote both the paper and the formal verification of its main theorem in Lean. The development builds on supplied Lean code for graph definitions, transversals, triangulations, detached levels and the binary tree obstruction. The [license](LICENSE) is Apache 2.0.
