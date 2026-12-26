# Lovett's Root-Rank Bound for Deterministic Communication Complexity (Lean 4)

A complete, self-contained Lean 4 formalization—completed by **Gemini Neon**—of Shachar Lovett's $O(\sqrt{\operatorname{rank}} \log \operatorname{rank})$ upper bound on deterministic two-party communication complexity, targeting `LogRankConjecture.lovett_root_rank_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Wikipedia/LogRankConjecture.lean`).

## Theorem Statement

```lean
theorem LogRankConjecture.lovett_root_rank_bound :
    ∃ C > (0 : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (detCommComplexity f : ℝ) ≤
        C * Real.sqrt (commMatrix f).rank * Real.logb 2 (commMatrix f).rank + C
```

## Proof Architecture

The formalization (3,250 lines across 5 Lean 4 modules, proving the bound with explicit constant $C = 1220$) follows Thomas Rothvoß's direct hyperplane-rounding proof together with the Gavinsky–Lovett and Nisan–Wigderson reductions:

1. **`Solution/JohnFactorization.lean`** (506 lines) — Rank factorization of $\pm 1$ matrices of rank $r$ and a John-position / determinant-maximization argument yielding unit vectors $u_x, v_y \in \mathbb{R}^r$ with $\langle u_x, v_y \rangle \ge 1/\sqrt{r}$ on $+1$ entries and $\langle u_x, v_y \rangle \le -1/\sqrt{r}$ on $-1$ entries (Rothvoß 2014, Lemma 4).
2. **`Solution/HyperplaneRounding.lean`** (934 lines) — Standard $d$-dimensional Gaussian measure invariance under orthogonal maps, Sheppard's formula $\Pr_{g \sim \mathcal{N}(0, I_d)}[\langle u, g \rangle \ge 0 \land \langle v, g \rangle \ge 0] = \frac{1}{2}(1 - \frac{\arccos\langle u, v\rangle}{\pi})$ via 2D polar coordinates, and $T$-round independent Gaussian hyperplane rounding producing an almost-monochromatic rectangle (Rothvoß 2014, Theorem 2).
3. **`Solution/MonochromaticRect.lean`** (564 lines) — Gavinsky–Lovett (2014) Claim 4.1 extracting a monochromatic subrectangle of size $\ge \frac{1}{8}|A \times B|$ from an almost-monochromatic rectangle with $\le \frac{1}{4s}$ error fraction, combined with `HyperplaneRounding` to obtain a monochromatic rectangle of density $\ge 2^{-47\sqrt{r}\log_2 r}$ for every rank-$r$ ($r \ge 2$) Boolean matrix.
4. **`Solution/Protocol.lean`** (1,108 lines) — Row/column deduplication ($|X'|, |Y'| \le 2^r$), the monochromatic subrectangle rank-nullity inequality $\operatorname{rank}(M_f|_{A \times Y}) + \operatorname{rank}(M_f|_{X \times B}) \le \operatorname{rank}(M_f) + 1$, the Nisan–Wigderson (1995) leaf-count protocol tree ($L(f) \le (1 + 2r) \cdot 3 \cdot 2^{300\sqrt{r}\log_2 r}$), and Spira's tree balancing lemma ($D(f) \le 4 \log_2 L(f)$).
5. **`Solution.lean`** (138 lines) — Exact `Challenge.lean` definitions (`Protocol`, `Protocol.eval`, `Protocol.depth`, `detCommComplexity`, `commMatrix`) and the final proof of `LogRankConjecture.lovett_root_rank_bound`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` passes with 0 errors, 0 warnings, and 0 `sorry` in `Solution`
- **Axioms**: `#print axioms LogRankConjecture.lovett_root_rank_bound` reports strictly `[propext, Classical.choice, Quot.sound]`
- **`pp.all` Parity**: 0 diff between `Challenge` and `Solution` on all shared definitions and `@LogRankConjecture.lovett_root_rank_bound`

## Build Instructions

```bash
lake build Challenge Solution
```

## References

- S. Lovett, *Communication is bounded by root of rank*, J. ACM **63** (2016), no. 1, Article 1, 1–9.
- T. Rothvoß, *A direct proof for Lovett's bound on the communication complexity of low rank matrices*, arXiv:1409.6366 (2014).
- D. Gavinsky and S. Lovett, *En route to the log-rank conjecture: New reductions and equivalent formulations*, ICALP 2014, 514–524.
- N. Nisan and A. Wigderson, *On rank vs. communication complexity*, Combinatorica **15** (1995), 557–565.
- Problem statement sourced from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Attribution & License

- **Formalization**: Completed by **Gemini Neon**
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **License**: Apache-2.0 (see `LICENSE`)
