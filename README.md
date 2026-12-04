# ChungLuShells — machine-checked results

Companion repository of the paper *"Main Shell Structure in Chung-Lu
Power-Law Graphs"*. It contains a Lean 4 / mathlib project that
formalizes and verifies the deterministic and asymptotic content of the paper:
`lake build` re-checks all proofs, and there are no unproven
placeholders (`sorry`-free).

Throughout, γ ∈ (2,3) is the power-law exponent, δ = γ−2, the weights
are wᵢ = (n/i)^(1/(γ−1)), S = ∑ᵢ wᵢ, and theorem/lemma names refer to
the labels of the paper (e.g. `thm:mainclique`); the doc-string of each
Lean statement names the paper result it belongs to.

## What is (and is not) formalized

The paper mixes six kinds of mathematics, of which the first five are
machine-checked: exact finite statements, the closed-form algebra of the
asymptotic proofs, every other deterministic step of the proofs, the
asymptotic calculus (∼, o(·), O(·), Θ(·), limits, "for n large",
uniformity in k) that turns the explicit bounds into the theorems as
stated, and the probabilistic arguments, carried out on the Chung-Lu
random graph defined as a probability space (sections 1 to 5 below). As
a result, the theorems of the paper on the central clique, on its halo
and on the main shell structure are proved in Lean from the definition
of the model, with no hypothesis other than 2 < γ < 3. What remains on
paper, namely the results imported from the literature (which enter the
harmonic-centrality theorems as explicit hypotheses), is listed in
section 6.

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

### 3. The deterministic steps of the probabilistic and asymptotic proofs

The proofs of the asymptotic theorems interleave deterministic steps
(finite sums, products and their bounds, sum-to-integral comparisons,
explicit integrals and changes of variables, exponent comparisons,
bookkeeping of constants) with probabilistic and asymptotic ones. All
the deterministic steps are formalized, in six further modules.

- `CliqueSteps.lean` and `CliqueAssembly.lean`: the proof of Theorem
  `thm:clique-size` (the rewriting of p_ij, the bounds on ij and on
  ij/x_n², the product bound on q_{i_max+t}, the Gaussian sum, the
  monotonicity of q_i, and the assembled bound
  Σ_{i>i_max} q_i ≤ 5 + √(32π(γ−1)i_max) + n·exp(−i_max/(128(γ−1))) for
  i_max ≥ 6), the deterministic steps of Theorem `thm:clique-weight` and
  of Lemma `lemma:W`, the two-sided bound `eqn:S-sharp` on S (by
  sum-to-integral comparison) with the exponent facts that follow it,
  the role of h_n, and Remark `rem:whaloweight-hyp`.
- `HaloSteps.lean` and `HaloAssembly.lean`: Lemma `lemma:whalo` and
  Lemma `lemma:uniform` in deterministic form, that is, for the exact
  sums φ(X) = Σ_{v∉X}(1 − Π_{u∈X}(1 − p_uv)) and
  H(X) = Σ_{v∉X} w_v(1 − Π_{u∈X}(1 − p_uv)) in place of E|∂X| and
  E[W(∂X)], for every n ≥ 1, with the explicit constant C of
  `lemma:uniform` (`Cunif`, and n₀ = 1); and every step of the proof of
  Lemma `lemma:whaloweight` (Steps 1 to 5, including the two-sided
  bound on H(X) in terms of the truncated Gamma integral J).
- `CentralSteps.lean`: the deterministic steps of Theorems
  `thm:central-halo-size` and `thm:central-halo-weight` (variance and
  double-sum bounds, tail sum of the squared weights), of Theorem
  `thm:harmonic-centrality-expected` (distance sandwiches, choice of ε′,
  final combination), and of Lemma `lem:distance-upper` (coupling, the
  exact count of the vertices of weight above x, the choice of β′, the
  inclusion of the giant-weight vertices in the certified clique, and
  the sphere step in any simple graph).
- `MartingaleSteps.lean`: the deterministic steps of Theorems
  `thm:main-shells-martingale` (the closed form of w̄_k including the
  factor λ^(δ^k), β_k ≥ β₀ > 0, the identity for M(V(k)) and its
  distance from w̄_{k+1}, the bias and error chains of Part 3, the
  summation of the one-step bounds, the choice of ε̂) and
  `thm:main-shells-uniform` (the constants c₁, c₂ of `eqn:wbar-uniform`,
  the ratio chain, the geometric sums of (U1) and (U3), (U2), (U4)),
  and the chain in the proof of Corollary `cor:ball-small`.

### 4. The asymptotic layer

Six further modules state the theorems of the paper with Lean's
asymptotic vocabulary (mathlib's `IsEquivalent` for ∼, `IsLittleO`,
`IsBigO`, `IsTheta`, `Tendsto` along `atTop`; "uniformly in k ≤ K(n)"
is `∀ᶠ n in atTop, ∀ k ≤ K n, …`) and derive them from the explicit
bounds of sections 1 to 3. Wherever a proof uses a property of the
random graph (an expectation identity, an independence property, a
Chernoff bound), that property is a hypothesis of the Lean theorem, on
real sequences or on random variables over an abstract probability
space (section 5 then proves these properties on the model); the generic probabilistic inferences (Markov and Chebyshev
inequalities turned into convergence in probability, tail bounds turned
into asymptotics of expectations, finite intersections of events of
probability tending to 1, diagonal sequences) are proved with mathlib's
measure theory.

- `AsymWeights.lean`: S ∼ ((γ−1)/(γ−2))·n with the Θ(n^(−b)) relative
  deficit, x_n and its correction term, Theorem `thm:mainclique` (the
  O(n^(−min{(γ−2)/(γ−1),(3−γ)/2})) relative error, Θ(n^((3−γ)/2)),
  o(√n)), h_n = Θ(n^(3−γ)), Lemma `lemma:W`, and the asymptotic parts of
  Theorems `thm:clique-size` and `thm:clique-weight`, including their
  laws of large numbers.
- `AsymHalo.lean`: the conclusions of Lemmas `lemma:whalo` and
  `lemma:whaloweight` (derived from `lemma:uniform`), Remark
  `rem:whaloweight-hyp`, Theorem `thm:maincliquehalo`, Corollary
  `cor:certified-halo-weight` with its closed form, and Theorems
  `thm:central-halo-size` and `thm:central-halo-weight`, including the
  Chebyshev laws of large numbers.
- `AsymShells.lean`: Theorem `thm:main-shells-martingale` (the closed
  form of Part 1, the comparisons of powers of n, the summation into
  O(exp(−n^β)), the passage from tail bounds to E[W_k] ∼ w̄_k and
  E|V(k+1)| ∼ w̄_k), Corollary `cor:main-shells-growth`, Theorem
  `thm:main-shells-uniform` (K(n), ρ_n, (U1) to (U5), and
  E[W_k] = w̄_k(1 + O(1/log log n)) uniformly in k ≤ K(n)), and
  Corollary `cor:ball-small`.
- `AsymHarmonic.lean`: Theorem `thm:harmonic-centrality-expected` (the
  three classes of vertices, the o(n/s_max) bookkeeping, both
  formulations, uniformly in v ∈ V(s)), Corollary `cor:clique-in-giant`,
  the asymptotic steps of Lemma `lem:distance-upper` (including the
  diagonal sequence ε′ → 0), and the deterministic core of Lemma
  `lemma:explore` (the BFS layers depend only on the edges at the
  explored vertices).
- `HarmGiant.lean`: distances, harmonic centrality and shell indices
  computed in the connected component of a vertex coincide with those
  computed in the whole graph, so Theorem
  `thm:harmonic-centrality-expected` holds for the whole graph.
- `AsymModel.lean`: connects the modules on the concrete model, so that
  the facts about the certified clique C̄_n = {1, …, i_max} assumed by
  `AsymHalo` and `AsymShells` (Lemma `lemma:W`, S = Θ(n), C̄_n
  eventually nonempty) are proved rather than assumed.

### 5. The probabilistic layer

The Chung-Lu graph is defined as a probability space, and the
probabilistic steps of the proofs are carried out on it. The sample
space is the finite set of edge configurations Ω_n = (unordered pairs of
vertices → Bool), with the product measure μ_{γ,n} of independent
Bernoulli(p_ij) coordinates, p_ij = min(w_i w_j/S, 1). Since the space
changes with n, convergence in probability is stated for the family:
P_n[|X_n − c| ≥ ε] → 0 for every ε > 0.

- `CLModel.lean`: the space and the measure; cylinder probabilities;
  functions that depend on disjoint sets of edges are independent, also
  conditionally on an event that depends on a further disjoint set of
  edges (the principle of deferred decisions); the halo ∂X as a random
  set, with P[v ∈ ∂X] = 1 − Π_{u∈X}(1 − p_uv), E|∂X| = φ(X),
  E[W(∂X)] = H(X), the independence of the indicators and the variance
  formulas (Lemmas `lemma:whalo`, `lemma:whaloweight`).
- `Chernoff.lean`: the multiplicative Chernoff bound `eqn:chernoff`,
  P[|Z − M| ≥ εM] ≤ 2 exp(−ε²M/(3b)), for sums of independent variables
  with values in [0, b], also in conditional form.
- `ProbFamily.lean`: convergence in probability for a family of
  probability spaces; the Markov and Chebyshev arguments.
- `GreedyClique.lean`: the central (greedy) clique C_n as a random set;
  C̄_n ⊆ C_n almost surely; P[i ∈ C_n] ≤ Π_{j≤i_max} p_ij; the
  independence property `eq:greedy-independence`; Theorems
  `thm:clique-size` and `thm:clique-weight` in full, including the laws
  of large numbers.
- `CentralHaloProb.lean`: Theorems `thm:central-halo-size` and
  `thm:central-halo-weight` in full (decompositions, union bounds,
  variance bounds, laws of large numbers), and Theorem
  `thm:maincliquehalo` and Corollary `cor:certified-halo-weight` with
  genuine expectations.
- `Exploration.lean` and `ExplorationFinal.lean`: the shells V(k) around
  the certified clique as random sets; the layers up to step k depend
  only on the edges with an endpoint in B(k−1); the conditional means
  `eqn:conditional-means`; the conditional Chernoff step and the
  one-step bound `eqn:good-event-bound`; and, in full, Theorem
  `thm:main-shells-martingale` (Parts 2 to 4), Corollary
  `cor:main-shells-growth`, Theorem `thm:main-shells-uniform` and
  Corollary `cor:ball-small`.
- `ExploreLemma.lean`: Lemma `lemma:explore`, for an arbitrary seed set.

### 6. Not formalized

- The results imported from the literature: the ultra-small-world
  lemma `lem:distance-upper`, via van der Hofstad's *Random Graphs and
  Complex Networks* vol. 2, Chapter 6, transferred from the
  Norros-Reittu graph by a coupling (whose deterministic part is
  formalized), and the law of large numbers for the giant component,
  via vdH vol. 2 / Bollobás-Janson-Riordan. They are hypotheses of the
  Lean versions of Lemma `lem:distance-upper`, Corollary
  `cor:clique-in-giant` and Theorem `thm:harmonic-centrality-expected`
  (`AsymHarmonic.lean`, `HarmGiant.lean`), whose remaining steps are
  checked.
- The numerical example after `eqn:S-sharp` (γ = 2.1, n = 10⁶).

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
| `CliqueSteps.lean` | Deterministic steps of Theorem `thm:clique-size` (p_ij rewriting, bounds on ij and ij/x_n², product bound, Gaussian sum, monotonicity of q_i), Theorem `thm:clique-weight`, Lemma `lemma:W`, `eqn:S-sharp` and the exponent facts after it, Corollary `cor:certified-halo-weight` (closed form), the role of h_n, Remark `rem:whaloweight-hyp` | ✓ |
| `CliqueAssembly.lean` | Proof of Theorem `thm:clique-size`, assembled: Σ_{i>i_max} q_i ≤ 5 + √(32π(γ−1)i_max) + n·exp(−i_max/(128(γ−1))) for i_max ≥ 6, n ≥ 2i_max | ✓ |
| `HaloSteps.lean` | Every step of the proofs of Lemma `lemma:whalo` (Steps 1 to 5), Lemma `lemma:whaloweight` (Steps 1 to 5) and the bullets of Lemma `lemma:uniform`: sums, products, sum-to-integral comparisons, changes of variables, truncated Gamma tails, ratio identities | ✓ |
| `HaloAssembly.lean` | Lemma `lemma:whalo` for φ(X) (every n ≥ 1); the two-sided bound on H(X) in the proof of Lemma `lemma:uniform`; Lemma `lemma:uniform` for φ(X) and H(X), with explicit C and n₀ = 1 | ✓ |
| `CentralSteps.lean` | Deterministic steps of Theorems `thm:central-halo-size`, `thm:central-halo-weight`, `thm:harmonic-centrality-expected` and Lemma `lem:distance-upper` | ✓ |
| `MartingaleSteps.lean` | Deterministic steps of Theorems `thm:main-shells-martingale` (Parts 1 to 4) and `thm:main-shells-uniform` (U1 to U5), and of Corollary `cor:ball-small` | ✓ |
| `AsymWeights.lean` | Asymptotics of S, x_n, h_n; Theorem `thm:mainclique`; Lemma `lemma:W`; Theorems `thm:clique-size` and `thm:clique-weight` (∼ and laws of large numbers) | ✓ |
| `AsymHalo.lean` | Conclusions of Lemmas `lemma:whalo`, `lemma:whaloweight`; Remark `rem:whaloweight-hyp`; Theorem `thm:maincliquehalo`; Corollary `cor:certified-halo-weight`; Theorems `thm:central-halo-size`, `thm:central-halo-weight` | ✓ |
| `AsymShells.lean` | Theorems `thm:main-shells-martingale`, `thm:main-shells-uniform`; Corollaries `cor:main-shells-growth`, `cor:ball-small` | ✓ |
| `AsymHarmonic.lean` | Theorem `thm:harmonic-centrality-expected`; Corollary `cor:clique-in-giant`; asymptotic steps of Lemma `lem:distance-upper`; deterministic core of Lemma `lemma:explore` | ✓ |
| `HarmGiant.lean` | Theorem `thm:harmonic-centrality-expected` for the whole graph: harmonic centrality and shell index computed in the connected component of v coincide with those computed in the whole graph | ✓ |
| `AsymModel.lean` | The asymptotic modules instantiated on the concrete model (certified clique, Lemma `lemma:W`, standing hypotheses of the shell theorems) | ✓ |
| `CLModel.lean` | The Chung-Lu graph as a probability space; independence and conditioning on disjoint edge sets; E\|∂X\| = φ(X), E[W(∂X)] = H(X), variances (Lemmas `lemma:whalo`, `lemma:whaloweight`) | ✓ |
| `Chernoff.lean` | The multiplicative Chernoff bound `eqn:chernoff` | ✓ |
| `ProbFamily.lean` | Convergence in probability for a family of probability spaces (Markov, Chebyshev) | ✓ |
| `GreedyClique.lean` | The central clique as a random set; `eq:greedy-independence`; Theorems `thm:clique-size`, `thm:clique-weight` in full | ✓ |
| `CentralHaloProb.lean` | Theorems `thm:central-halo-size`, `thm:central-halo-weight`, `thm:maincliquehalo` and Corollary `cor:certified-halo-weight` in full | ✓ |
| `Exploration.lean`, `ExplorationFinal.lean` | Deferred decisions, `eqn:conditional-means`, `eqn:good-event-bound`; Theorems `thm:main-shells-martingale`, `thm:main-shells-uniform`, Corollaries `cor:main-shells-growth`, `cor:ball-small` in full | ✓ |
| `ExploreLemma.lean` | Lemma `lemma:explore` | ✓ |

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
