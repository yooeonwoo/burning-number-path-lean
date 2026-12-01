# Burning Number of Path Graphs in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of Bonato–Janssen–Roshanbin (2016), matching `BurningNumberConjecture.burning_number_conjecture.variants.path` from `google-deepmind/formal-conjectures`: for every $n \ge 1$, the burning number of the path graph $P_n$ equals $\lceil \sqrt{n} \rceil$.

## Proof Overview

- **Exact path distance:** Proves `(pathGraph n).dist u v = |u - v|` via explicit walks and walk induction.
- **Upper bound (`b(P_n) ≤ ⌈√n⌉`):** With $k = \lceil \sqrt{n} \rceil$, places fire centers covering consecutive intervals of odd lengths $2k - 1, 2k - 3, \dots, 1$ (clamped to $n - 1$).
- **Lower bound (`⌈√n⌉ ≤ b(P_n)`):** Any $k$-round burning sequence covers at most $\sum_{i=0}^{k-1} (2(k - 1 - i) + 1) = k^2$ vertices, forcing $n \le k^2$.

## References

- Anthony Bonato, Jeannette Janssen, and Elham Roshanbin (2016), *How to burn a graph*, Internet Mathematics 12, 85–100, `arXiv:1507.06524`.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Paper/BurningNumberConjecture.lean`.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
