# ChungLuShells — machine-checked results

Companion repository of the paper *"Main Shell Structure in Chung-Lu
Power-Law Graphs"*. It contains a Lean 4 / mathlib project that
formalizes and verifies the non-asymptotic core of the paper:
`lake build` re-checks all proofs, and there are no unproven
placeholders (`sorry`-free).

Throughout, γ ∈ (2,3) is the power-law exponent, δ = γ−2, the weights
are wᵢ = (n/i)^(1/(γ−1)), S = ∑ᵢ wᵢ, and theorem/lemma names refer to
the labels of the paper (e.g. `thm:mainclique`); the doc-string of each
Lean statement names the paper result it belongs to.

## What is (and is not) formalized

The paper mixes three kinds of mathematics, of which the first two are
machine-checked.

### 1. Exact finite or deterministic statements

- The Chung-Lu expectation identities of Theorem `thm:chungluloop` and
  of the loop-free variant (including the bounds S − n ≤ E[2m] ≤ S and
  the fact that admissibility makes the clamp in p_ij superfluous) are
  verified in `CLBasics.lean`.
- The clique threshold computation of Theorem `thm:mainclique`, with S
  replaced by its asymptotic value ((γ−1)/(γ−2))·n (the condition
  w_max²·i^(2/(1−γ)) ≥ S then holds exactly for i up to
  ((γ−2)/(γ−1))^((γ−1)/2) · n^((3−γ)/2), with equality at the
  boundary), is verified in `MainClique.lean`. The true S is smaller
  by Θ(w_max), and taking the integer part adds a relative error
  Θ(n^(−(3−γ)/2)), so the paper states this closed form only up to a
  factor 1 + O(n^(−min{(γ−2)/(γ−1), (3−γ)/2})); these steps are on
  paper. The
  same file verifies Remark
  `rem:imax-sharp`: the identity
  (⌊x⌋+2)(⌊x⌋+1) − x² = ⌊x⌋(3−2f) + 2 − f² > 0, the equivalence
  "(⌊x⌋+1)⌊x⌋ ≤ x² iff ⌊x⌋(1−2f) ≤ f²", and the sufficiency of
  f ≥ 1/2.
- Lemma `lemma:intGamma` (∫₀^∞ t^(1−γ)(1−e^(−t)) dt = Γ(3−γ)/(γ−2)) is
  verified in `GammaIntegral.lean`, including the integrability check
  discussed in its proof.
- The pointwise inequalities and integral evaluations consumed by the
  sandwich proofs of Lemma `lemma:whalo` and Lemma `lemma:whaloweight`
  are verified in `Sandwich.lean`: 1−p ≤ e^(−p); the waste function
  g(x) = x − (1−e^(−x)) satisfies 0 ≤ g, g(x) ≤ x and g(x) ≤ x²/2 (via
  e^(−x) ≤ 1 − x + x²/2 for x ≥ 0), so g ≤ h = min(x, x²/2) with h
  nondecreasing on [0,∞); the light- and heavy-vertex integrals
  ∫₁^T y^(2−γ) dy ≤ T^(3−γ)/(3−γ) and
  ∫_T^∞ y^(1−γ) dy = T^(2−γ)/(γ−2), the algebra producing C_γ and the
  rewriting S(W/S)^(γ−1) = W(W/S)^(γ−2); and, for `lemma:whaloweight`,
  the bound log(1−p) ≥ −p − p² on [0,1/2] (the function ψ and its
  derivative p(1−2p)/(1−p), exactly as in the proof) and
  1 − e^(−ε) ≤ min(1, ε).
- Theorem `thm:harmonic-centrality` (with the −1/(2k+1) correction, in
  both the vertex-sum and the shell-sum form) is verified in
  `Harmonic.lean` for an arbitrary finite connected graph and nonempty
  clique — the formal hypotheses matching "v in the giant component,
  around the certified clique"; the key step is the hierarchical-path
  bound d(v,u) ≤ k + i + 1. The same file verifies the shell-Lipschitz
  bound idx(u) ≤ d(u,v) + idx(v) (`eqn:shell-lipschitz`), used in the
  proof of Theorem `thm:harmonic-centrality-expected`.

### 2. The closed-form algebra inside the asymptotic proofs

- The exponent computation and the multiplicative constant of Lemma
  `lemma:W`, the exponent recursions of Theorem `thm:main-shells-martingale`
  together with their closed forms (1−δᵏ)/(1−δ) and 1 − δ^(k+1)/2, and
  the growth exponent δᵏ(1−δ)/2 > 0 behind Corollary
  `cor:main-shells-growth` are verified in `Exponents.lean`.
- The regime inequalities used to check the three conditions of
  `eqn:theta-conditions` in Part 3 of the martingale proof — in
  particular (γ−1)(γ−2) < 2 on (2,3), δ^(k+1)/2 < 1/(γ−1) for all
  k ≥ 0 (hypothesis (b) of Lemma `lemma:whaloweight`), and
  δ^(k+1)/2 < δ/(1+δ) = 1 − 1/(γ−1) for all k ≥ 0 (hypothesis (c),
  including the identity) — are verified in
  `Hypotheses.lean`.
- The supporting inequalities of the martingale proof — the conditional
  variance bound ∑ w_v² q_v(1−q_v) ≤ w_max ∑ w_v q_v, the positivity of
  the Bernstein exponent β_k of `eqn:beta-exponent`, the contraction
  |x^δ − 1| ≤ |x − 1|, and the bookkeeping of the auxiliary constants
  of Part 3 (the bias ε_k + (2+ε_k)ε̂ < 1/2 and the closing of the
  error chain at ε_k + 4ε̂ = ε_{k+1}, under ε_k = 4kε̂, k ≤ K−1,
  ε̂ ≤ 1/(8K)) — are verified in `Concentration.lean`.
- The exponent identities of the central-clique halo section
  (`sec:halocentralclique`), including the negative-discriminant
  argument, are verified in `CentralHalo.lean`.
- The new ingredients of the growing-horizon Theorem
  `thm:main-shells-uniform` — the rate constants of Lemma
  `lemma:uniform`, the horizon bound of point (U1), the comparison of
  point (U4), the admissibility of ε̂ = 1/(8K²) — are verified in
  `UniformShells.lean`.

### 3. Not formalized (deliberately)

The asymptotic and probabilistic scaffolding — the ∼ and o(·) calculus
over families of weight vectors, the sum-to-integral comparisons for
monotone integrands in the proofs of `lemma:whalo` and
`lemma:whaloweight`, the measure-theoretic side of the exploration
filtration (the principle of deferred decisions, including the
exploration step `lemma:explore`, and the conditional Chernoff bound), and the results imported from the literature (the
ultra-small-world lemma `lem:distance-upper`, via van der Hofstad's
*Random Graphs and Complex Networks* vol. 2, Chapter 6, transferred from
the Norros-Reittu graph by a coupling, and the law of large numbers for
the giant component, via vdH vol. 2 /
Bollobás–Janson–Riordan) — is **not** formalized: every inequality our
own arguments consume is machine-checked, but those arguments
themselves live on paper, or in the cited references.

## File map

| Lean file | Paper result | Status |
|---|---|---|
| `Exponents.lean` | Lemma `lemma:W` (exponent of *n*, multiplicative constant); Theorem `thm:main-shells-martingale` (exponent recursions for Γ(3−γ) and S + closed forms + in-proof steps); Corollary `cor:main-shells-growth` (growth exponent δᵏ(1−δ)/2 > 0) | ✓ |
| `Hypotheses.lean` | The regime inequalities behind the three theta-conditions of Lemma `lemma:uniform`: (γ−1)(γ−2) < 2; the base and step forms, and the unified δ^(k+1)/2 < 1/(γ−1) (hypothesis (b) of Lemma `lemma:whaloweight`) and δ^(k+1)/2 < δ/(1+δ) = 1 − 1/(γ−1) (hypothesis (c), with the identity); the R'_k exponent comparison | ✓ |
| `MainClique.lean` | Theorem `thm:mainclique`, leading order (idealized S = ((γ−1)/(γ−2))·n): the boundary identity w_max²·i^(2/(1−γ)) = S at i = ((γ−2)/(γ−1))^((γ−1)/2) n^((3−γ)/2), plus both monotonicity directions (condition holds below, fails above); Remark `rem:imax-sharp` (floor identity, the ⌊x⌋+1 iff-criterion, the f ≥ 1/2 sufficiency) | ✓ |
| `CLBasics.lean` | Remark (min clamp superfluous under admissibility); Theorem `thm:chungluloop` (expected degree = wᵢ; expected degree sum = S; E[2m] = S + (∑wᵢ²)/S via 2∑_{i≤j} = ordered double sum + diagonal); loop-free variant (expected degree wᵢ(1−wᵢ/S), bounds S−n ≤ E[2m] ≤ S) | ✓ |
| `GammaIntegral.lean` | Lemma `lemma:intGamma`: ∫₀^∞ t^(1−γ)(1−e^(−t)) dt = Γ(3−γ)/(γ−2), by the paper's integration by parts with both integrability checks | ✓ |
| `Sandwich.lean` | The ingredients of the sandwich proofs: 1−p ≤ e^(−p); the waste function g with 0 ≤ g ≤ x and g ≤ x²/2 (via e^(−x) ≤ 1−x+x²/2); g ≤ h = min(x, x²/2), h nondecreasing; the Step-5 integrals ∫₁^T y^(2−γ) ≤ T^(3−γ)/(3−γ) and ∫_T^∞ y^(1−γ) = T^(2−γ)/(γ−2); the C_γ algebra and S(W/S)^(γ−1) = W(W/S)^(γ−2); log(1−p) ≥ −p−p² on [0,1/2] (via ψ and ψ′ = p(1−2p)/(1−p)); 1−e^(−ε) ≤ min(1,ε) | ✓ |
| `Harmonic.lean` | Theorem `thm:harmonic-centrality`: hierarchical-path distance bound d(v,u) ≤ k+i+1 and the lower bound Σᵢ \|V(i)\|/(k+i+1) − 1/(2k+1) ≤ harm(v), in both vertex-sum and shell-sum form; the shell-Lipschitz bound idx(u) ≤ d(u,v) + idx(v) (`eqn:shell-lipschitz`, used in the proof of Theorem `thm:harmonic-centrality-expected`) | ✓ |
| `Concentration.lean` | Ingredients of the martingale proof of Theorem `thm:main-shells-martingale`: positivity of the Chernoff exponent β_k = 1 − δ^(k+2)/2 − 1/(γ−1); the one-step variance bound Σ wᵢ²qᵢ(1−qᵢ) ≤ b·Σ wᵢqᵢ; the contraction \|x^δ − 1\| ≤ \|x − 1\|; the Part-3 constants (bias ε_k+(2+ε_k)ε̂ < 1/2, error chain closes at ε_k+4ε̂ = ε_{k+1}) | ✓ |
| `CentralHalo.lean` | Exponent identities of the central-clique halo section (`sec:halocentralclique`): the Chebyshev exponents 1 − (γ−2)²/2 − (5−γ)/4 = (3−γ)(2γ−3)/4 > 0 (size LLN) and (3−γ)(2γ²−9γ+11)/(4(γ−1)) > 0 (weight LLN; the quadratic has negative discriminant, proved by completing the square); the variance/mean exponent −(3−γ)(γ²−2γ+2)/(2(γ−1)) < 0 for the certified-halo weight; the tail-sum exponent identity 2/(γ−1) + (3−γ)(1 − 2/(γ−1)) = 1 + (3−γ)(γ−2)/(γ−1) for ∑_{i>h_n} wᵢ² | ✓ |
| `UniformShells.lean` | Ingredients of the growing-horizon Theorem `thm:main-shells-uniform` and of the rate in Lemma `lemma:uniform`: a = min(3−γ, (γ−2)/2) > 0 bounds all four occurring powers, with the collapse θ^p ≤ θ^a; b = (γ−2)/(γ−1) ∈ (0,1); the accuracy ε̂ = 1/(8K²) is Part-3 admissible with 4K·ε̂ = 1/(2K); the horizon bound δ^(K+1) ≥ δ·y^(−c) whenever K ≤ c·log y/log(1/δ) (point (U1), with y in the role of log n); δ(1−δ)/2 ≤ 1/8 < 1/(γ−1) (point (U4)); the uniform λ-factor bound \|λ^(δᵏ) − 1\| ≤ \|λ − 1\| (point (U1), via the contraction of `Concentration.lean`) | ✓ |

Statements are kept as close to the paper as Lean allows; where Lean
forces an extra hypothesis or a sharper formulation, this is recorded
in the doc-string.

## Real-world networks

The directory [`realworld`](realworld) is independent of the Lean
project: it contains the Python code and the derived data of the
section "Experiments on real-world networks" of the paper (shells and harmonic
centrality in the Twitch Gamers graph, in six snapshots of the
Internet AS graph and in a symmetrized web graph of the .uk domains,
against the mean-field prediction). Package versions are pinned in
[`requirements.txt`](requirements.txt). See its
[README](realworld/README.md).

## Synthetic experiments

The directory [`simulations`](simulations), also independent of the Lean
project, contains the Python code and the outputs of the synthetic
experiments of the paper: the mean-field approximation of the main
shells against Monte Carlo simulations and against the asymptotic
estimates, and the distribution of harmonic centrality in Chung-Lu
graphs, with the lower bound from the main shells and the rooted
exploration. Its [README](simulations/README.md) maps every synthetic
table and figure of the paper to the command that produces it.

## Building

```
lake exe cache get   # fetch the mathlib build cache
lake build           # a successful build = all proofs check
```

Pinned to mathlib `v4.35.0-rc2` (toolchain `leanprover/lean4:v4.35.0-rc2`).

## License

The code, the Lean formalization and the derived data in this repository
(the outputs in `simulations/output`, `realworld/output` and
`realworld/harmonic`) are released under the Apache License, Version 2.0
(see [`LICENSE`](LICENSE)). The raw input data are not part of the
repository: they are downloaded by `realworld/fetch.sh` (or as described in
[`realworld/README.md`](realworld/README.md)) and remain subject to the
terms of their providers (CAIDA, the Twitch Gamers dataset, and the
Laboratory for Web Algorithmics).
