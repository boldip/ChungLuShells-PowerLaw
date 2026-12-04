/-
  Elementary (deterministic) steps of the proofs of Theorem
  `thm:main-shells-martingale` (Parts 1-3), of Theorem
  `thm:main-shells-uniform` (points U1-U4) and of Corollary
  `cor:ball-small`.

  Notation: `δ = γ - 2 ∈ (0,1)`, `G = Γ(3-γ) > 0`, `S > 0`,
  `w̄_0 = λ S^(1-δ/2)`, `w̄_{k+1} = G S^(3-γ) w̄_k^δ` (and `3-γ = 1-δ`).
  Probabilistic statements are not formalized here: each theorem is the
  deterministic inequality or identity that the paper uses at the step
  named in its doc-string.
-/
import Mathlib
import ChungLuShells.Exponents
import ChungLuShells.Hypotheses
import ChungLuShells.Concentration
import ChungLuShells.UniformShells

open Real Finset

namespace ChungLuShells

/-! ### Part 1 of the proof of `thm:main-shells-martingale` -/

/-- The deterministic shell weights `w̄_k` of `thm:main-shells-martingale`:
`w̄_0 = λ S^(1-δ/2)` and `w̄_{k+1} = G S^(1-δ) w̄_k^δ`
(with `G = Γ(3-γ)`, `1-δ = 3-γ`). -/
noncomputable def wbar (lam G S δ : ℝ) : ℕ → ℝ
  | 0 => lam * S ^ (1 - δ / 2)
  | k + 1 => G * S ^ (1 - δ) * (wbar lam G S δ k) ^ δ

/-- `thm:main-shells-martingale`, Part 1: the closed form
`w̄_k = λ^(δ^k) G^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)`, proved by the
"straightforward induction" of the paper (the three bullets: exponent of
`Γ(3-γ)` via `gammaExp_step`, exponent of `S` via `sExp_step`, and
`λ^(δ^k) ↦ λ^(δ^(k+1))`). -/
theorem wbar_closed {lam G S δ : ℝ} (hl : 0 < lam) (hG : 0 < G) (hS : 0 < S)
    (hδ1 : δ ≠ 1) (k : ℕ) :
    wbar lam G S δ k
      = lam ^ (δ ^ k) * G ^ ((1 - δ ^ k) / (1 - δ)) * S ^ (1 - δ ^ (k + 1) / 2) := by
  induction k with
  | zero => simp [wbar]
  | succ k ih =>
      rw [wbar, ih, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hl.le, ← Real.rpow_mul hG.le, ← Real.rpow_mul hS.le]
      have hGe : G ^ ((1 - δ ^ (k + 1)) / (1 - δ))
          = G * G ^ ((1 - δ ^ k) / (1 - δ) * δ) := by
        rw [← gammaExp_step hδ1 k, Real.rpow_add hG, Real.rpow_one]
      have hSstep : (1 - δ) + (1 - δ ^ (k + 1) / 2) * δ = 1 - δ ^ (k + 1 + 1) / 2 := by
        have h := sExp_step (δ + 2) k
        rw [show δ + 2 - 2 = δ by ring, show 3 - (δ + 2) = 1 - δ by ring] at h
        exact h
      have hSe : S ^ (1 - δ ^ (k + 1 + 1) / 2)
          = S ^ (1 - δ) * S ^ ((1 - δ ^ (k + 1) / 2) * δ) := by
        rw [← hSstep, Real.rpow_add hS]
      rw [hGe, hSe, pow_succ δ k]
      ring

/-- Positivity of `w̄_k` (used implicitly throughout the proof of
`thm:main-shells-martingale`, e.g. in dividing by `w̄_k` in Part 3). -/
theorem wbar_pos {lam G S δ : ℝ} (hl : 0 < lam) (hG : 0 < G) (hS : 0 < S)
    (k : ℕ) : 0 < wbar lam G S δ k := by
  induction k with
  | zero => simp only [wbar]; positivity
  | succ k ih => simp only [wbar]; positivity

/-- `thm:main-shells-martingale`, Part 1, display `eqn:beta-exponent`:
`β_k = 1 - δ^(k+2)/2 - 1/(γ-1) ≥ 1 - δ²/2 - 1/(γ-1) > 0` for all `k ≥ 0`,
with `δ = γ-2`, `γ ∈ (2,3)` (the smallest exponent is `β_0`). -/
theorem beta_exponent_ge {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1) ≤ 1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1) ∧
      0 < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1) := by
  have hpow : (γ - 2) ^ (k + 2) ≤ (γ - 2) ^ 2 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  refine ⟨by linarith, ?_⟩
  have h := bernstein_exponent_pos h2 h3 0
  simpa using h

/-! ### Part 2 -/

/-- `thm:main-shells-martingale`, Part 2, the per-vertex variance bound
`Var(w_v I_v | F_k) = w_v² q_v (1-q_v) ≤ w_v² q_v ≤ w_max w_v q_v`,
for `q ∈ [0,1]` and `0 ≤ w ≤ b` (`b = w_max`); only `q ≥ 0` is used.  The summed version is
`step_variance_le` in `Concentration.lean`. -/
theorem var_term_le {w q b : ℝ} (hw0 : 0 ≤ w) (hwb : w ≤ b) (hq0 : 0 ≤ q) :
    w ^ 2 * q * (1 - q) ≤ w ^ 2 * q ∧ w ^ 2 * q ≤ b * w * q := by
  constructor
  · have : 0 ≤ w ^ 2 * q := by positivity
    nlinarith
  · have : 0 ≤ w * q := mul_nonneg hw0 hq0
    nlinarith

/-! ### Part 3 -/

/-- `thm:main-shells-martingale`, Part 3, the identity
`M(V(k)) = Γ(3-γ) S^(3-γ) W_k^δ = w̄_{k+1} (W_k/w̄_k)^δ`, from the
recursion for `w̄` (here `W ≥ 0`, `w̄_k > 0`). -/
theorem M_eq_wbar_ratio {lam G S δ W : ℝ} (hl : 0 < lam) (hG : 0 < G)
    (hS : 0 < S) (hW : 0 ≤ W) (k : ℕ) :
    G * S ^ (1 - δ) * W ^ δ
      = wbar lam G S δ (k + 1) * (W / wbar lam G S δ k) ^ δ := by
  have hw := wbar_pos (δ := δ) hl hG hS k
  have hwδ : 0 < (wbar lam G S δ k) ^ δ := Real.rpow_pos_of_pos hw δ
  rw [wbar, Real.div_rpow hW hw.le]
  field_simp

/-- `thm:main-shells-martingale`, Part 3: `|M(V(k)) - w̄_{k+1}| ≤ ε_k w̄_{k+1}`
whenever `|W_k/w̄_k - 1| ≤ ε_k` (defining property of `Ω_k`), via the
contraction `|x^δ - 1| ≤ |x - 1|` (`abs_rpow_sub_one_le`), `0 < δ ≤ 1`. -/
theorem M_sub_wbar_le {lam G S δ W εk : ℝ} (hl : 0 < lam) (hG : 0 < G)
    (hS : 0 < S) (hW : 0 ≤ W) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ)
    (hε : |W / wbar lam G S δ k - 1| ≤ εk) :
    |G * S ^ (1 - δ) * W ^ δ - wbar lam G S δ (k + 1)|
      ≤ εk * wbar lam G S δ (k + 1) := by
  have hw := wbar_pos (δ := δ) hl hG hS k
  have hw1 := wbar_pos (δ := δ) hl hG hS (k + 1)
  rw [M_eq_wbar_ratio hl hG hS hW k]
  have hc := abs_rpow_sub_one_le (div_nonneg hW hw.le) hδ0 hδ1
  calc |wbar lam G S δ (k + 1) * (W / wbar lam G S δ k) ^ δ - wbar lam G S δ (k + 1)|
      = wbar lam G S δ (k + 1) * |(W / wbar lam G S δ k) ^ δ - 1| := by
        rw [← abs_of_pos hw1, ← abs_mul, abs_of_pos hw1]; ring_nf
    _ ≤ wbar lam G S δ (k + 1) * εk :=
        mul_le_mul_of_nonneg_left (hc.trans hε) hw1.le
    _ = εk * wbar lam G S δ (k + 1) := by ring

/-- `thm:main-shells-martingale`, Part 3, first inequality of the multline
bounding `|E[W_{k+1} | F_k] - w̄_{k+1}|`:
`|H - R - w| ≤ |H - M| + |M - w| + R` for `R ≥ 0`. -/
theorem cond_mean_triangle {H R M w : ℝ} (hR : 0 ≤ R) :
    |H - R - w| ≤ |H - M| + |M - w| + R := by
  calc |H - R - w| = |(H - M) + (M - w) + (-R)| := by ring_nf
    _ ≤ |H - M| + |M - w| + |-R| := abs_add_three _ _ _
    _ = |H - M| + |M - w| + R := by rw [abs_neg, abs_of_nonneg hR]

/-- `thm:main-shells-martingale`, Part 3, the multline after the
correction bounds: if `|H - M| ≤ ε̂ M`, `|M - w| ≤ ε_k w`,
`0 ≤ R ≤ ε̂ w` (and `ε̂, w ≥ 0`), then, since `M ≤ (1+ε_k) w`,
`|H - R - w| ≤ (ε_k + (2+ε_k) ε̂) w`.  (`w ≥ 0` is not needed.)  With `H = H(V(k))`,
`M = M(V(k))`, `R = R_k`, `w = w̄_{k+1}` this is the bound on
`|E[W_{k+1}|F_k] - w̄_{k+1}|`; with `H = φ(V(k))`, `M = W_k`,
`R = R'_k`, `w = w̄_k` it is the "similarly" bound on
`|E[|V(k+1)| | F_k] - w̄_k|` (see `cond_mean_bias_V`). -/
theorem cond_mean_bias {H R M w εh εk : ℝ} (hεh : 0 ≤ εh)
    (hHM : |H - M| ≤ εh * M) (hMw : |M - w| ≤ εk * w) (hR0 : 0 ≤ R)
    (hRw : R ≤ εh * w) :
    |H - R - w| ≤ (εk + (2 + εk) * εh) * w := by
  have hM : M ≤ (1 + εk) * w := by
    have := (abs_le.mp hMw).2; linarith
  have h1 := cond_mean_triangle (H := H) (M := M) (w := w) hR0
  have h2 : εh * M ≤ εh * ((1 + εk) * w) := mul_le_mul_of_nonneg_left hM hεh
  nlinarith

/-- `thm:main-shells-martingale`, Part 3, the `|V(k+1)|` version
("and similarly"): with `|φ(V(k)) - W_k| ≤ ε̂ W_k`,
`|W_k - w̄_k| ≤ ε_k w̄_k` and `0 ≤ R'_k ≤ ε̂ w̄_k`,
`|φ(V(k)) - R'_k - w̄_k| ≤ (ε_k + (2+ε_k) ε̂) w̄_k`. -/
theorem cond_mean_bias_V {φ R' Wk wk εh εk : ℝ} (hεh : 0 ≤ εh)
    (hφ : |φ - Wk| ≤ εh * Wk) (hW : |Wk - wk| ≤ εk * wk) (hR0 : 0 ≤ R')
    (hRw : R' ≤ εh * wk) :
    |φ - R' - wk| ≤ (εk + (2 + εk) * εh) * wk :=
  cond_mean_bias hεh hφ hW hR0 hRw

/-- `thm:main-shells-martingale`, Part 3, the main error chain (multline
after the Chernoff step) together with the "In particular" lower bound:
with `ε_k = 4kε̂`, `0 ≤ k ≤ K-1`, `K ≥ 1`, `0 < ε̂ ≤ 1/(8K)`, `w ≥ 0`,
`c = ε_k + (2+ε_k)ε̂`, if `|X - E| ≤ ε̂ E` and `|E - w| ≤ c w`, then
`|X - w| ≤ 4(k+1)ε̂ w = ε_{k+1} w`, and `E ≥ w/2` (since `c ≤ 1/2`).
Here `X = W_{k+1}`, `E = E[W_{k+1}|F_k]`, `w = w̄_{k+1}` (or
`X = |V(k+1)|`, `w = w̄_k`). -/
theorem error_chain_step {K k εh w X E : ℝ} (hK : 1 ≤ K) (hk0 : 0 ≤ k)
    (hk : k ≤ K - 1) (hε0 : 0 < εh) (hεK : εh ≤ 1 / (8 * K)) (hw : 0 ≤ w)
    (hXE : |X - E| ≤ εh * E)
    (hEw : |E - w| ≤ (4 * k * εh + (2 + 4 * k * εh) * εh) * w) :
    |X - w| ≤ 4 * (k + 1) * εh * w ∧ w / 2 ≤ E := by
  set c := 4 * k * εh + (2 + 4 * k * εh) * εh with hc
  have hc2 : c < 1 / 2 := eps_bias_lt_half hK hk0 hk hε0 hεK
  have hchain := eps_chain_total hK hk0 hk hε0 hεK
  have hE1 : E ≤ (1 + c) * w := by have := (abs_le.mp hEw).2; linarith
  have hE2 : (1 - c) * w ≤ E := by have := (abs_le.mp hEw).1; linarith
  refine ⟨?_, ?_⟩
  · have htri : |X - w| ≤ |X - E| + |E - w| := abs_sub_le X E w
    have h1 : εh * E ≤ εh * ((1 + c) * w) := mul_le_mul_of_nonneg_left hE1 hε0.le
    have h2 : (εh * (1 + c) + c) * w ≤ 4 * (k + 1) * εh * w :=
      mul_le_mul_of_nonneg_right (by rw [hc]; linarith) hw
    nlinarith
  · have : (1 / 2) * w ≤ (1 - c) * w := mul_le_mul_of_nonneg_right (by linarith) hw
    linarith

/-- `thm:main-shells-martingale`, Part 3: the comparison of the two
Chernoff exponents, `1 - δ^(k+1)/2 > 1 - δ^(k+2)/2 - 1/(γ-1)` (so that
`w̄_k ≥ w̄_{k+1}/w_max` for `n` large), with `δ = γ-2`, `γ ∈ (2,3)`. -/
theorem chernoff_exponent_compare {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1) < 1 - (γ - 2) ^ (k + 1) / 2 := by
  -- the difference of the two exponents is `1/(γ-1) - δ^(k+1)(1-δ)/2`,
  -- and `δ^(k+1)(1-δ)/2 ≤ δ(1-δ)/2 ≤ 1/8 < 1/(γ-1)` (`u4_exponent`)
  have hδ0 : (0:ℝ) ≤ γ - 2 := by linarith
  have hpow : (γ - 2) ^ (k + 1) ≤ γ - 2 := by
    have := pow_le_pow_of_le_one hδ0 (by linarith : γ - 2 ≤ 1) (by omega : 1 ≤ k + 1)
    simpa using this
  have hu := u4_exponent h2 h3
  have hm : (γ - 2) ^ (k + 1) * (1 - (γ - 2)) ≤ (γ - 2) * (1 - (γ - 2)) :=
    mul_le_mul_of_nonneg_right hpow (by linarith)
  have heq : (γ - 2) ^ (k + 2) = (γ - 2) ^ (k + 1) * (γ - 2) := pow_succ _ _
  rw [heq]
  nlinarith

/-- `thm:main-shells-martingale`, Part 3, summing `eqn:good-event-bound`:
if `a_0 = 0` (`P[Ω_0^c] = 0`) and `a_{k+1} ≤ a_k + b_k` for `k < K`, then
`a_K ≤ Σ_{k<K} b_k`. -/
theorem good_event_sum (a b : ℕ → ℝ) (K : ℕ) (h0 : a 0 = 0)
    (hstep : ∀ k < K, a (k + 1) ≤ a k + b k) :
    a K ≤ ∑ k ∈ range K, b k := by
  induction K with
  | zero => simp [h0]
  | succ K ih =>
      rw [sum_range_succ]
      have := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
      have := hstep K (Nat.lt_succ_self K)
      linarith

/-- `thm:main-shells-martingale`, end of Part 3: with `K = k+1` and
`ε̂ = min(ε/(4K), 1/(8K))` (for `ε > 0`), `0 < ε̂ ≤ 1/(8K)` and
`ε_K = 4Kε̂ ≤ ε`. -/
theorem eps_hat_choice {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    0 < min (ε / (4 * ((k : ℝ) + 1))) (1 / (8 * ((k : ℝ) + 1))) ∧
      min (ε / (4 * ((k : ℝ) + 1))) (1 / (8 * ((k : ℝ) + 1))) ≤ 1 / (8 * ((k : ℝ) + 1)) ∧
      4 * ((k : ℝ) + 1) * min (ε / (4 * ((k : ℝ) + 1))) (1 / (8 * ((k : ℝ) + 1))) ≤ ε := by
  have hK : (0:ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨lt_min (by positivity) (by positivity), min_le_right _ _, ?_⟩
  calc 4 * ((k : ℝ) + 1) * min (ε / (4 * ((k : ℝ) + 1))) (1 / (8 * ((k : ℝ) + 1)))
      ≤ 4 * ((k : ℝ) + 1) * (ε / (4 * ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = ε := by field_simp

/-! ### Point (U1) of the proof of `thm:main-shells-uniform` -/

/-- `thm:main-shells-uniform`, point (U1): the exponent of `Γ(3-γ)` in
the closed form, `(1-δ^k)/(1-δ)`, lies in `[0, 1/(1-δ)]` for `δ ∈ (0,1)`. -/
theorem gammaExp_mem {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (k : ℕ) :
    0 ≤ (1 - δ ^ k) / (1 - δ) ∧ (1 - δ ^ k) / (1 - δ) ≤ 1 / (1 - δ) := by
  have hp0 : 0 < δ ^ k := pow_pos h0 k
  have hp1 : δ ^ k ≤ 1 := pow_le_one₀ h0.le h1.le
  have hd : 0 < 1 - δ := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, div_le_div_of_nonneg_right (by linarith) hd.le⟩

/-- Auxiliary for (U1): for `G > 0` and `e ∈ [0, E]`,
`min(1, G^E) ≤ G^e ≤ max(1, G^E)`. -/
theorem rpow_mem_min_max {G E e : ℝ} (hG : 0 < G) (he0 : 0 ≤ e) (heE : e ≤ E) :
    min 1 (G ^ E) ≤ G ^ e ∧ G ^ e ≤ max 1 (G ^ E) := by
  rcases le_or_gt 1 G with hG1 | hG1
  · exact ⟨min_le_of_left_le (Real.one_le_rpow hG1 he0),
      le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hG1 heE)⟩
  · exact ⟨min_le_of_right_le (Real.rpow_le_rpow_of_exponent_ge hG hG1.le heE),
      le_max_of_le_left (Real.rpow_le_one hG.le hG1.le he0)⟩

/-- `thm:main-shells-uniform`, point (U1), the constants of
`eqn:wbar-uniform`: if `λ' ∈ [1/2, 2]`, `G > 0`, `S > 0` and
`e ∈ [0, 1/(1-δ)]`, then `c₁ S^a ≤ λ' G^e S^a ≤ c₂ S^a` with
`c₁ = (1/2) min(1, G^(1/(1-δ)))` and `c₂ = 2 max(1, G^(1/(1-δ)))`
(both positive, depending on `γ` only). -/
theorem wbar_uniform_const {lam' G S δ a e : ℝ} (hl1 : 1 / 2 ≤ lam') (hl2 : lam' ≤ 2)
    (hG : 0 < G) (hS : 0 < S) (he0 : 0 ≤ e) (heE : e ≤ 1 / (1 - δ)) :
    1 / 2 * min 1 (G ^ (1 / (1 - δ))) * S ^ a ≤ lam' * G ^ e * S ^ a ∧
      lam' * G ^ e * S ^ a ≤ 2 * max 1 (G ^ (1 / (1 - δ))) * S ^ a := by
  obtain ⟨hlo, hhi⟩ := rpow_mem_min_max hG he0 heE
  have hSa : 0 < S ^ a := Real.rpow_pos_of_pos hS a
  have hm : 0 < min 1 (G ^ (1 / (1 - δ))) :=
    lt_min one_pos (Real.rpow_pos_of_pos hG _)
  have hGe : 0 < G ^ e := Real.rpow_pos_of_pos hG e
  constructor
  · apply mul_le_mul_of_nonneg_right _ hSa.le
    nlinarith
  · apply mul_le_mul_of_nonneg_right _ hSa.le
    nlinarith

/-- Auxiliary for (U1): "`λ^(δ^k)` always lies between `λ` and `1`":
for `x > 0`, `0 < t ≤ 1`, `min(x,1) ≤ x^t ≤ max(x,1)`. -/
theorem rpow_between {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min x 1 ≤ x ^ t ∧ x ^ t ≤ max x 1 := by
  have h := rpow_mem_min_max (E := 1) hx ht0 ht1
  rw [Real.rpow_one] at h
  rw [min_comm, max_comm]
  exact h

/-- `thm:main-shells-uniform`, point (U1), display `eqn:wbar-uniform`:
if `λ ∈ [1/2, 2]` (true for `n` large since `λ_n → 1`), `G, S > 0` and
`δ ∈ (0,1)`, then for every `k ≥ 0`,
`c₁ S^(1-δ^(k+1)/2) ≤ w̄_k ≤ c₂ S^(1-δ^(k+1)/2)` with the constants of
`wbar_uniform_const`. -/
theorem wbar_uniform {lam G S δ : ℝ} (hl1 : 1 / 2 ≤ lam) (hl2 : lam ≤ 2)
    (hG : 0 < G) (hS : 0 < S) (h0 : 0 < δ) (h1 : δ < 1) (k : ℕ) :
    1 / 2 * min 1 (G ^ (1 / (1 - δ))) * S ^ (1 - δ ^ (k + 1) / 2) ≤ wbar lam G S δ k ∧
      wbar lam G S δ k ≤ 2 * max 1 (G ^ (1 / (1 - δ))) * S ^ (1 - δ ^ (k + 1) / 2) := by
  have hl : 0 < lam := by linarith
  rw [wbar_closed hl hG hS (ne_of_lt h1)]
  obtain ⟨hlo, hhi⟩ := rpow_between hl (pow_pos h0 k).le (pow_le_one₀ h0.le h1.le)
  have hl1' : 1 / 2 ≤ lam ^ (δ ^ k) := le_trans (le_min hl1 (by norm_num)) hlo
  have hl2' : lam ^ (δ ^ k) ≤ 2 := le_trans hhi (max_le hl2 (by norm_num))
  obtain ⟨he0, heE⟩ := gammaExp_mem h0 h1 k
  exact wbar_uniform_const hl1' hl2' hG hS he0 heE

/-- `thm:main-shells-uniform`, point (U1), the ratio chain: if
`c₁ S^(e_j) ≤ w_j ≤ c₂ S^(e_j)` for all `j` with `e_j = 1 - δ^(j+1)/2`,
`c₁, c₂ > 0`, `S ≥ 1`, `δ ∈ (0,1)`, then for `j ≤ K`,
`w_{j+1}/w_j ≥ (c₁/c₂) S^((1-δ)δ^(j+1)/2) ≥ (c₁/c₂) S^((1-δ)δ^(K+1)/2)`. -/
theorem wbar_ratio_ge (w : ℕ → ℝ) {c1 c2 S δ : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hS : 1 ≤ S) (h0 : 0 < δ) (h1 : δ < 1)
    (hb : ∀ j, c1 * S ^ (1 - δ ^ (j + 1) / 2) ≤ w j ∧
      w j ≤ c2 * S ^ (1 - δ ^ (j + 1) / 2))
    {j K : ℕ} (hjK : j ≤ K) :
    c1 / c2 * S ^ ((1 - δ) * δ ^ (j + 1) / 2) ≤ w (j + 1) / w j ∧
      c1 / c2 * S ^ ((1 - δ) * δ ^ (K + 1) / 2)
        ≤ c1 / c2 * S ^ ((1 - δ) * δ ^ (j + 1) / 2) := by
  have hS0 : 0 < S := by linarith
  have hwj : 0 < w j :=
    lt_of_lt_of_le (mul_pos hc1 (Real.rpow_pos_of_pos hS0 _)) (hb j).1
  constructor
  · rw [le_div_iff₀ hwj]
    calc c1 / c2 * S ^ ((1 - δ) * δ ^ (j + 1) / 2) * w j
        ≤ c1 / c2 * S ^ ((1 - δ) * δ ^ (j + 1) / 2) * (c2 * S ^ (1 - δ ^ (j + 1) / 2)) :=
          mul_le_mul_of_nonneg_left (hb j).2 (by positivity)
      _ = c1 * (S ^ ((1 - δ) * δ ^ (j + 1) / 2) * S ^ (1 - δ ^ (j + 1) / 2)) := by
          field_simp
      _ = c1 * S ^ (1 - δ ^ (j + 1 + 1) / 2) := by
          rw [← Real.rpow_add hS0]; congr 2; ring
      _ ≤ w (j + 1) := (hb (j + 1)).1
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hS
    have hp : δ ^ (K + 1) ≤ δ ^ (j + 1) :=
      pow_le_pow_of_le_one h0.le h1.le (by omega)
    have : 0 ≤ 1 - δ := by linarith
    have := mul_le_mul_of_nonneg_left hp this
    linarith

/-! ### Geometric sums: (U1) end, (U3), Corollary `cor:ball-small` -/

/-- Auxiliary: if `a_j ≤ r a_{j+1}` for `j < N`, `0 ≤ r ≤ 1` and `a ≥ 0`,
then `a` is nondecreasing on `[0, N]` ("`w̄_j` is increasing in
`j ≤ K(n)+1`", (U1)). -/
theorem mono_of_ratio (a : ℕ → ℝ) {r : ℝ} {N : ℕ} (hr1 : r ≤ 1)
    (ha : ∀ j, 0 ≤ a j) (hrat : ∀ j < N, a j ≤ r * a (j + 1)) :
    ∀ m ≤ N, ∀ i ≤ m, a i ≤ a m := by
  intro m
  induction m with
  | zero => intro _ i hi; rw [Nat.le_zero.mp hi]
  | succ m ih =>
      intro hm i hi
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · have h1 := ih (by omega) i (by omega)
        have h2 := hrat m (by omega)
        have h3 : r * a (m + 1) ≤ a (m + 1) := by nlinarith [ha (m + 1)]
        linarith
      · rw [show i = m + 1 by omega]

/-- `thm:main-shells-uniform`, end of point (U1): if `a_j ≥ 0` and
`a_j ≤ r a_{j+1}` for `j < m`, with `0 ≤ r ≤ 1/2`, then
`Σ_{j≤m} a_j ≤ a_m/(1-r) ≤ 2 a_m`. -/
theorem geom_sum_le (a : ℕ → ℝ) {r : ℝ} {m : ℕ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (ha : ∀ j, 0 ≤ a j) (hrat : ∀ j < m, a j ≤ r * a (j + 1)) :
    ∑ j ∈ range (m + 1), a j ≤ a m / (1 - r) ∧ a m / (1 - r) ≤ 2 * a m := by
  have hr1 : 0 < 1 - r := by linarith
  -- (1-r) Σ_{j≤m} a_j ≤ a_m, by induction on m
  have key : ∀ m', m' ≤ m → (1 - r) * ∑ j ∈ range (m' + 1), a j ≤ a m' := by
    intro m'
    induction m' with
    | zero => intro _; simp; nlinarith [ha 0]
    | succ m' ih =>
        intro hm
        rw [sum_range_succ, mul_add]
        have h1 := ih (by omega)
        have h2 := hrat m' (by omega)
        linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hr1, mul_comm]; exact key m le_rfl
  · rw [div_le_iff₀ hr1]; nlinarith [ha m]

/-- `thm:main-shells-uniform`, point (U3), the chain for `R_k` with
`k = m+1 ≥ 1`: if `W_j ≤ 2 w̄_j` for `j < k`, `w̄ ≥ 0`, `0 ≤ r ≤ 1/2` and
`w̄_j ≤ r w̄_{j+1}` for `j < N` with `k+1 ≤ N`, then
`Σ_{j<k} W_j ≤ 2 Σ_{j<k} w̄_j ≤ 4 w̄_{k-1} ≤ 4 r² w̄_{k+1}`. -/
theorem U3_R_chain (W wb : ℕ → ℝ) {r : ℝ} {N m : ℕ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hwb : ∀ j, 0 ≤ wb j) (hrat : ∀ j < N, wb j ≤ r * wb (j + 1)) (hm : m + 2 ≤ N)
    (hW : ∀ j < m + 1, W j ≤ 2 * wb j) :
    ∑ j ∈ range (m + 1), W j ≤ 2 * ∑ j ∈ range (m + 1), wb j ∧
      2 * ∑ j ∈ range (m + 1), wb j ≤ 4 * wb m ∧
      4 * wb m ≤ 4 * r ^ 2 * wb (m + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sum]
    exact sum_le_sum fun j hj => hW j (mem_range.mp hj)
  · have := (geom_sum_le wb (m := m) hr0 hr hwb (fun j hj => hrat j (by omega))).1.trans
      (geom_sum_le wb (m := m) hr0 hr hwb (fun j hj => hrat j (by omega))).2
    linarith
  · have h1 := hrat m (by omega)
    have h2 := hrat (m + 1) (by omega)
    have h3 : r * wb (m + 1) ≤ r * (r * wb (m + 2)) := mul_le_mul_of_nonneg_left h2 hr0
    nlinarith

/-- `thm:main-shells-uniform`, point (U3), the chain for `R'_k` with
`k = m+2 ≥ 2`: if `i_max ≤ w̄_0/√S`, `w̄ ≥ 0`, `0 ≤ r ≤ 1/2`,
`w̄_j ≤ r w̄_{j+1}` for `j < N` with `k ≤ N`, `S > 0`, then
`i_max + 2 Σ_{0<j<k} w̄_{j-1} ≤ w̄_0/√S + 4 w̄_{k-2} ≤ (S^(-1/2) + 4r²) w̄_k`
(written with `1/√S = S^(-1/2)`; `w̄_0 ≤ w̄_k` comes from the ratio
hypothesis). -/
theorem U3_Rprime_chain (wb : ℕ → ℝ) {r S imax : ℝ} {N m : ℕ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) (hS : 0 < S) (hwb : ∀ j, 0 ≤ wb j)
    (hrat : ∀ j < N, wb j ≤ r * wb (j + 1)) (hm : m + 2 ≤ N)
    (himax : imax ≤ wb 0 / Real.sqrt S) :
    imax + 2 * ∑ j ∈ Ico 1 (m + 2), wb (j - 1) ≤ wb 0 / Real.sqrt S + 4 * wb m ∧
      wb 0 / Real.sqrt S + 4 * wb m ≤ (1 / Real.sqrt S + 4 * r ^ 2) * wb (m + 2) := by
  have hsum : ∑ j ∈ Ico 1 (m + 2), wb (j - 1) = ∑ j ∈ range (m + 1), wb j := by
    rw [sum_Ico_eq_sum_range]
    simp
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  refine ⟨?_, ?_⟩
  · rw [hsum]
    have := (geom_sum_le wb (m := m) hr0 hr hwb (fun j hj => hrat j (by omega))).1.trans
      (geom_sum_le wb (m := m) hr0 hr hwb (fun j hj => hrat j (by omega))).2
    linarith
  · have hmono := mono_of_ratio wb (by linarith) hwb hrat (m + 2) hm 0 (by omega)
    have h1 := hrat m (by omega)
    have h2 := hrat (m + 1) (by omega)
    have h3 : r * wb (m + 1) ≤ r * (r * wb (m + 2)) := mul_le_mul_of_nonneg_left h2 hr0
    have h4 : wb 0 / Real.sqrt S ≤ wb (m + 2) / Real.sqrt S :=
      div_le_div_of_nonneg_right hmono hsq.le
    have h5 : wb (m + 2) / Real.sqrt S = 1 / Real.sqrt S * wb (m + 2) := by ring
    nlinarith

/-- `thm:main-shells-uniform`, point (U3), the case `k = 1` of the `R'_k`
chain ("the middle sum is empty for `k ≤ 1`"):
`i_max ≤ w̄_0/√S ≤ (S^(-1/2) + 4r²) w̄_1`, given `w̄_0 ≤ r w̄_1`,
`r ≤ 1/2`, `w̄_1 ≥ 0`. -/
theorem U3_Rprime_k1 {r S imax w0 w1 : ℝ} (hr : r ≤ 1 / 2) (hS : 0 < S)
    (hw1' : 0 ≤ w1) (hrat : w0 ≤ r * w1) (himax : imax ≤ w0 / Real.sqrt S) :
    imax ≤ (1 / Real.sqrt S + 4 * r ^ 2) * w1 := by
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hw1 : w0 ≤ w1 := by nlinarith
  have h4 : w0 / Real.sqrt S ≤ w1 / Real.sqrt S := div_le_div_of_nonneg_right hw1 hsq.le
  have h5 : w1 / Real.sqrt S = 1 / Real.sqrt S * w1 := by ring
  have h6 : 0 ≤ 4 * r ^ 2 * w1 := by positivity
  nlinarith

/-- `thm:main-shells-uniform`, point (U3) (and `cor:ball-small`):
`i_max ≤ w̄_0/√S`, because every vertex of the certified clique has weight
at least `√S`: for a finite set `s` with `w_v ≥ √S` on `s`,
`|s| ≤ (Σ_{v∈s} w_v)/√S` (`S > 0`). -/
theorem imax_le_weight_div {ι : Type*} (s : Finset ι) (w : ι → ℝ) {S : ℝ} (hS : 0 < S)
    (hw : ∀ v ∈ s, Real.sqrt S ≤ w v) :
    (s.card : ℝ) ≤ (∑ v ∈ s, w v) / Real.sqrt S := by
  have hsq : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  rw [le_div_iff₀ hsq]
  have := Finset.card_nsmul_le_sum s w (Real.sqrt S) hw
  rw [nsmul_eq_mul] at this
  exact this

/-- Corollary `cor:ball-small`, first chain, with `K = m+1`: if
`|B(K)| = i_max + Σ_{k=1}^{K} |V(k)|`, `|V(k)| ≤ 2 w̄_{k-1}` for
`1 ≤ k ≤ K`, `w̄ ≥ 0`, `0 ≤ r ≤ 1/2` and `w̄_j ≤ r w̄_{j+1}` for `j < K-1`,
then `|B(K)| ≤ i_max + 2 Σ_{j<K} w̄_j ≤ i_max + 4 w̄_{K-1}`. -/
theorem ball_small_chain (V wb : ℕ → ℝ) {r imax B : ℝ} {m : ℕ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) (hwb : ∀ j, 0 ≤ wb j) (hrat : ∀ j < m, wb j ≤ r * wb (j + 1))
    (hB : B = imax + ∑ k ∈ range (m + 1), V (k + 1))
    (hV : ∀ k < m + 1, V (k + 1) ≤ 2 * wb k) :
    B ≤ imax + 2 * ∑ j ∈ range (m + 1), wb j ∧
      imax + 2 * ∑ j ∈ range (m + 1), wb j ≤ imax + 4 * wb m := by
  refine ⟨?_, ?_⟩
  · rw [hB, mul_sum]
    have := sum_le_sum fun k hk => hV k (mem_range.mp hk)
    linarith
  · have := (geom_sum_le wb hr0 hr hwb hrat).1.trans (geom_sum_le wb hr0 hr hwb hrat).2
    linarith

/-- Corollary `cor:ball-small`, second chain, with `K = m+1`: if
`w̄_{K-1} ≤ c₂ S^(1-δ^K/2)` (from `eqn:wbar-uniform`), `S ≥ 1`,
`0 ≤ δ ≤ 1`, `c₂ ≥ 0`, then `w̄_{K-1} ≤ c₂ S^(1-δ^(K+1)/2)`; and if
moreover `i_max ≤ w̄_{K-1}` (true for `n` large since
`i_max ≤ w̄_0/√S = o(w̄_{K-1})`), then
`i_max + 4 w̄_{K-1} ≤ 5 c₂ S · S^(-δ^(K+1)/2)`. -/
theorem ball_small_bound {wK imax c2 S δ : ℝ} {m : ℕ} (hS : 1 ≤ S) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hc2 : 0 ≤ c2) (hw : wK ≤ c2 * S ^ (1 - δ ^ (m + 1) / 2)) :
    wK ≤ c2 * S ^ (1 - δ ^ (m + 2) / 2) ∧
      (imax ≤ wK → imax + 4 * wK ≤ 5 * c2 * S * S ^ (-(δ ^ (m + 2) / 2))) := by
  have hS0 : 0 < S := by linarith
  have hp : δ ^ (m + 2) ≤ δ ^ (m + 1) := pow_le_pow_of_le_one h0 h1 (by omega)
  have hmon : S ^ (1 - δ ^ (m + 1) / 2) ≤ S ^ (1 - δ ^ (m + 2) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hS (by linarith)
  have hw' : wK ≤ c2 * S ^ (1 - δ ^ (m + 2) / 2) :=
    hw.trans (mul_le_mul_of_nonneg_left hmon hc2)
  refine ⟨hw', fun hi => ?_⟩
  have hsplit : S ^ (1 - δ ^ (m + 2) / 2) = S * S ^ (-(δ ^ (m + 2) / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add hS0, Real.rpow_one]
  rw [hsplit] at hw'
  linarith

/-! ### Points (U2) and (U4) -/

/-- `thm:main-shells-uniform`, point (U4): for `S ≥ 1` and `δ ∈ (0,1)`,
`S^(-(1-δ)δ^(k+1)/2) ≥ S^(-δ(1-δ)/2)` uniformly in `k ≥ 0`. -/
theorem U4_rpow_ge {S δ : ℝ} (hS : 1 ≤ S) (h0 : 0 < δ) (h1 : δ < 1) (k : ℕ) :
    S ^ (-(δ * (1 - δ) / 2)) ≤ S ^ (-((1 - δ) * δ ^ (k + 1) / 2)) := by
  apply Real.rpow_le_rpow_of_exponent_le hS
  have hp : δ ^ (k + 1) ≤ δ := by
    have := pow_le_pow_of_le_one h0.le h1.le (by omega : 1 ≤ k + 1)
    simpa using this
  have : (1 - δ) * δ ^ (k + 1) ≤ (1 - δ) * δ :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  linarith

/-- `thm:main-shells-uniform`, point (U2), second and third bullets:
`1/(γ-1) - δ/2 > 0` and `1 - δ/2 - 1/(γ-1) > 0` for `γ ∈ (2,3)`,
`δ = γ-2` (from `base_hyp_b` and the case `k = 0` of `hyp_c_all` in
`Hypotheses.lean`). -/
theorem U2_exponents {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    0 < 1 / (γ - 1) - (γ - 2) / 2 ∧ 0 < 1 - (γ - 2) / 2 - 1 / (γ - 1) := by
  have hb := base_hyp_b h2 h3
  have hc := hyp_c_all h2 h3 0
  simp only [zero_add, pow_one] at hc
  exact ⟨by linarith, by linarith⟩

end ChungLuShells
