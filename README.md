# Near-linear planar four-coloring in Lean 4

Yuta Inoue, Ken-ichi Kawarabayashi, Atsuyuki Miyashita, Bojan Mohar, Carsten Thomassen, and Mikkel Thorup. [*The Four Color Theorem with Linearly Many Reducible Configurations and Near-Linear Time Coloring*](https://arxiv.org/abs/2603.24880v4), arXiv:2603.24880v4, 2026.

This repository proves the paper's main theorem (Theorem 1.1) in Lean 4.

> **Theorem 1.1.** *We can 4-color a planar graph of order* $n$ *in* $O(n\log n)$ *time.*

**[Theorem 1.1 in Lean](Proof/FourColoring.lean)**

The algorithm takes a simple planar graph in compressed sparse row (CSR) format and computes a planar embedding before coloring it. The Lean theorem establishes correctness and the $O(n\log n)$ running time in **GraphMinor's word-RAM model**. The proof uses a word size of $\Theta(\log(n+2))$ bits. [GraphMinor word-RAM definition](https://github.com/mahdi-jfri/GraphMinor/blob/6b9cb9ddc400e857e358d92034f1211eb2ca7bee/GraphMinor/Compute/Basic.lean)

## Source build resources

Measured on x86-64 Ubuntu Linux with an AMD EPYC 9965 and Lean 4.37.0, building Mathlib and the proof from source.

- **CPU time** — 22.14 core-hours.
- **RAM** — allow 32 GB for a single build job. Parallel jobs use more memory.
- **Disk** — allow 24 GB of free space.

## Build

Run these commands from the repository root. The Lean version is pinned in [`lean-toolchain`](lean-toolchain).

```sh
git submodule update --init
lake --no-cache build FourColoring:elabArts
```

The build checks the main theorem and builds its dependencies from source. Set `LEAN_NUM_THREADS` to adjust build parallelism.

Check the main theorem’s axiom dependencies after building:

```sh
printf '%s\n' 'import FourColoring' '#print axioms DFlat.Ram.planar_four_coloring_in_nlogn' | lake env lean --stdin
```

```text
'DFlat.Ram.planar_four_coloring_in_nlogn' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Credit

Lean 4 formalization by Rintaro Matsuo.

The linear-time planar embedding implementation builds on GraphMinor by MohammadTaghi Hajiaghayi and Mahdi JafariRaviz. [GraphMinor source](https://github.com/mahdi-jfri/GraphMinor/tree/6b9cb9ddc400e857e358d92034f1211eb2ca7bee)

The reducible configurations and discharging rules come from the paper's supplementary repositories. [Reducible configurations](https://github.com/near-linear-4ct/reducible-configurations/tree/c2ce7a96e35256201526e2abb51a39d04a588b53) · [Discharging rule source](https://github.com/near-linear-4ct/computer-checks/tree/6cb85666ce89cf8bd813132e4c5dd56053e367a5)

## License

- Project code — [Apache License 2.0](LICENSE)
- [GraphMinor](https://github.com/mahdi-jfri/GraphMinor/tree/6b9cb9ddc400e857e358d92034f1211eb2ca7bee) — [Apache License 2.0](https://github.com/mahdi-jfri/GraphMinor/blob/6b9cb9ddc400e857e358d92034f1211eb2ca7bee/LICENSE)
- [Reducible configurations](https://github.com/near-linear-4ct/reducible-configurations/tree/c2ce7a96e35256201526e2abb51a39d04a588b53) and [discharging rules](https://github.com/near-linear-4ct/computer-checks/tree/6cb85666ce89cf8bd813132e4c5dd56053e367a5) — [MIT License](LICENSE-MIT)
