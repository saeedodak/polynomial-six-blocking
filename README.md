# Polynomial width for 6-blocking partitions

[Read the paper (PDF)](polynomial-six-blocking.pdf) · [See the Lean proofs](polynomial-six/proofs/Lax420267Proofs/Results.lean) · [Follow the proof guide](polynomial-six/README.md)

A path is *clean* if its vertices belong to pairwise distinct parts of a partition. A partition is **6-blocking** if every part induces a connected subgraph and every clean path has at most six edges. Its width is the size of the largest part.

Theorem 1 gives an explicit width bound for finite simple graphs of bounded layered treewidth. For planar graphs with maximum degree $\Delta$, one positive width function satisfies both

- $f(\Delta) \le 10^{33}(\Delta+1)^{27}$ for all $\Delta \ge 0$, and
- $f(\Delta) = O(\Delta^{26}(\log_2 \Delta)^4)$ as $\Delta$ tends to infinity.

The formalization uses [combinatorial planarity](polynomial-six/concepts/Lax420267/Sphere.lean). The graph embeds as a subgraph of the one-skeleton of a finite sphere triangulation. Equivalence with a crossing-free Euclidean drawing is outside the formalization.

## Theorem statements

| Result | Lean theorem |
| --- | --- |
| [Bound for layered treewidth](polynomial-six/concepts/Lax420267/Treewidth.lean) | `treewidthChecked` |
| [Explicit polynomial for planar graphs](polynomial-six/concepts/Lax420267/Planar.lean) | `mainChecked` |
| [One function satisfying both estimates](polynomial-six/concepts/Lax420267/Growth.lean) | `combinedChecked` |

## Check the proofs

The [Lax project](polynomial-six/) contains the statements, proofs and [annotated LaTeX source](polynomial-six/paper/main.tex). It pins Lean 4.33.0 and mathlib. The local build passed kernel replay with Lax CLI 0.1.51. All three final proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.

Follow the [Lax setup guide](https://laxarchive.org/contributing.html). From the root of a clone of this repository, run

```sh
lax build polynomial-six --replay
lax serve polynomial-six
```

The [manifest](polynomial-six/manifest.yaml) credits **GPT-6.3 Astra** for the Lean formalization.

## License

[Apache License 2.0](LICENSE)
