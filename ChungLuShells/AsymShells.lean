/-
  Asymptotic steps of the main shell structure: Theorem
  `thm:main-shells-martingale`, Corollary `cor:main-shells-growth`,
  Theorem `thm:main-shells-uniform` and Corollary `cor:ball-small`.

  The deterministic steps are in `MartingaleSteps.lean` and
  `UniformShells.lean`; here we prove the passages to the limit
  ("for `n` large", `∼`, `o(·)`, `O(·)`, `Θ(·)`) that turn them into the
  asymptotic statements of the paper.

  Standing hypotheses (structure `Standing`): `2 < γ < 3`, `δ = γ - 2`,
  `G = Γ(3-γ) > 0` (any positive constant works), the sequence
  `λ_n → 1` of Lemma `lemma:W` (so that `w̄_0 = λ_n S^(1-δ/2)`), and
  `a n ≤ S_n ≤ b n` eventually (a consequence of `S ∼ ((γ-1)/(γ-2)) n`).
  The weight of the heaviest vertex is `w_max = n^(1/(γ-1))`.
  Probability-specific facts (conditional Chernoff bound, exploration
  filtration, union bounds) enter as explicit hypotheses.
-/
import Mathlib
import ChungLuShells.MartingaleSteps

open Real Filter Topology Asymptotics Finset MeasureTheory

namespace ChungLuShells

namespace AsymShells

open ChungLuShells

/-! ### Standing hypotheses and notation -/

/-- Standing hypotheses of Section `sec:main-shell-structure`:
`γ ∈ (2,3)`, `G = Γ(3-γ) > 0`, `λ_n → 1` (Lemma `lemma:W`), and
`a n ≤ S_n ≤ b n` for `n` large (from `S ∼ ((γ-1)/(γ-2)) n`). -/
structure Standing (γ G a b : ℝ) (lam S : ℕ → ℝ) : Prop where
  h2 : 2 < γ
  h3 : γ < 3
  hG : 0 < G
  ha : 0 < a
  hb : 0 < b
  hlam : Tendsto lam atTop (𝓝 1)
  hS : ∀ᶠ n : ℕ in atTop, a * n ≤ S n ∧ S n ≤ b * n

/-- The deterministic shell weights `w̄_k` at size `n`
(`wbar` of `MartingaleSteps.lean`, with `λ = λ_n`, `S = S_n`, `δ = γ-2`). -/
noncomputable abbrev wb (lam S : ℕ → ℝ) (G γ : ℝ) (n k : ℕ) : ℝ :=
  wbar (lam n) G (S n) (γ - 2) k

/-- The `S`-exponent `e_k = 1 - δ^(k+1)/2` of `w̄_k`. -/
noncomputable abbrev ex (γ : ℝ) (k : ℕ) : ℝ := 1 - (γ - 2) ^ (k + 1) / 2

/-- The closed form `Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)` of part 1. -/
noncomputable abbrev cf (S : ℕ → ℝ) (G γ : ℝ) (n k : ℕ) : ℝ :=
  G ^ ((1 - (γ - 2) ^ k) / (1 - (γ - 2))) * S n ^ ex γ k

/-- The weight of the heaviest vertex, `w_max = n^(1/(γ-1))`. -/
noncomputable abbrev wmax (γ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 / (γ - 1))

section basic

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

lemma Standing.d0 (St : Standing γ G a b lam S) : 0 < γ - 2 := by linarith [St.h2]
lemma Standing.d1 (St : Standing γ G a b lam S) : γ - 2 < 1 := by linarith [St.h3]

lemma ex_mem {γ : ℝ} (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (k : ℕ) :
    1 / 2 ≤ ex γ k ∧ ex γ k ≤ 1 := by
  have hp0 : 0 < (γ - 2) ^ (k + 1) := pow_pos h0 _
  have hp1 : (γ - 2) ^ (k + 1) ≤ 1 := pow_le_one₀ h0.le h1.le
  constructor <;> simp only [ex] <;> linarith

lemma ex_mono {γ : ℝ} (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) {j k : ℕ} (hjk : j ≤ k) :
    ex γ j ≤ ex γ k := by
  have : (γ - 2) ^ (k + 1) ≤ (γ - 2) ^ (j + 1) :=
    pow_le_pow_of_le_one h0.le h1.le (by omega)
  simp only [ex]; linarith

lemma ex_strict {γ : ℝ} (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) {j k : ℕ} (hjk : j < k) :
    ex γ j < ex γ k := by
  have : (γ - 2) ^ (k + 1) < (γ - 2) ^ (j + 1) :=
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  simp only [ex]; linarith

/-- Eventually `n ≥ 1`, `S_n ≥ 1`, `a n ≤ S_n ≤ b n` and `λ_n ∈ [1/2, 2]`. -/
lemma Standing.ev (St : Standing γ G a b lam S) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ∧ 1 ≤ S n ∧ a * n ≤ S n ∧ S n ≤ b * n ∧
      1 / 2 ≤ lam n ∧ lam n ≤ 2 := by
  have hl := St.hlam.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hl, St.hS, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / a)] with n hl hS hn1 hna
  refine ⟨hn1, ?_, hS.1, hS.2, hl.1, hl.2⟩
  have : 1 ≤ a * n := by
    rw [div_le_iff₀ St.ha] at hna; linarith
  linarith [hS.1]

end basic

/-! ### Point (U1): uniform two-sided bounds on `w̄_k` -/

section bounds

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `thm:main-shells-uniform`, point (U1), display `eqn:wbar-uniform`
"for all `k ≥ 0` and all `n` large": there are `0 < c₁ ≤ c₂` with
`c₁ S^(1-δ^(k+1)/2) ≤ w̄_k ≤ c₂ S^(1-δ^(k+1)/2)` for all `k`, eventually
in `n` (because `λ_n → 1`). -/
theorem wbar_bounds_S (St : Standing γ G a b lam S) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∀ᶠ n : ℕ in atTop, ∀ k,
      c1 * S n ^ ex γ k ≤ wb lam S G γ n k ∧ wb lam S G γ n k ≤ c2 * S n ^ ex γ k := by
  have hm : 0 < min 1 (G ^ (1 / (1 - (γ - 2)))) :=
    lt_min one_pos (Real.rpow_pos_of_pos St.hG _)
  have hM : 0 < max 1 (G ^ (1 / (1 - (γ - 2)))) := lt_max_of_lt_left one_pos
  refine ⟨1 / 2 * min 1 (G ^ (1 / (1 - (γ - 2)))), 2 * max 1 (G ^ (1 / (1 - (γ - 2)))),
    by positivity, by positivity, ?_⟩
  filter_upwards [St.ev] with n hn k
  exact wbar_uniform hn.2.2.2.2.1 hn.2.2.2.2.2 St.hG (by linarith [hn.2.1]) St.d0 St.d1 k

/-- The same bounds on the scale of `n`: `C₁ n^(1-δ^(k+1)/2) ≤ w̄_k ≤
C₂ n^(1-δ^(k+1)/2)` for all `k`, eventually in `n` (from
`eqn:wbar-uniform` and `a n ≤ S ≤ b n`); this is the uniform form of
the `Θ(·)` estimates used throughout the proof of
`thm:main-shells-martingale`. -/
theorem wbar_bounds_n (St : Standing γ G a b lam S) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∀ᶠ n : ℕ in atTop, ∀ k,
      C1 * (n : ℝ) ^ ex γ k ≤ wb lam S G γ n k ∧ wb lam S G γ n k ≤ C2 * (n : ℝ) ^ ex γ k := by
  obtain ⟨c1, c2, hc1, hc2, h⟩ := wbar_bounds_S St
  have hm : 0 < min 1 a := lt_min one_pos St.ha
  have hM : 0 < max 1 b := lt_max_of_lt_left one_pos
  refine ⟨c1 * min 1 a, c2 * max 1 b, by positivity, by positivity, ?_⟩
  filter_upwards [h, St.ev] with n h hn k
  obtain ⟨he0, he1⟩ := ex_mem St.d0 St.d1 k
  have hn0 : (0:ℝ) ≤ n := by linarith [hn.1]
  have hne : (0:ℝ) ≤ (n : ℝ) ^ ex γ k := Real.rpow_nonneg hn0 _
  have hlo : (a * n) ^ ex γ k ≤ S n ^ ex γ k :=
    Real.rpow_le_rpow (mul_nonneg St.ha.le hn0) hn.2.2.1 (by linarith)
  have hhi : S n ^ ex γ k ≤ (b * n) ^ ex γ k :=
    Real.rpow_le_rpow (by linarith [hn.2.1]) hn.2.2.2.1 (by linarith)
  rw [Real.mul_rpow St.ha.le hn0] at hlo
  rw [Real.mul_rpow St.hb.le hn0] at hhi
  have ha' := rpow_mem_min_max (E := 1) St.ha (by linarith : (0:ℝ) ≤ ex γ k) he1
  have hb' := rpow_mem_min_max (E := 1) St.hb (by linarith : (0:ℝ) ≤ ex γ k) he1
  rw [Real.rpow_one] at ha' hb'
  constructor
  · have h1 : min 1 a * (n : ℝ) ^ ex γ k ≤ a ^ ex γ k * (n : ℝ) ^ ex γ k :=
      mul_le_mul_of_nonneg_right ha'.1 hne
    calc c1 * min 1 a * (n : ℝ) ^ ex γ k = c1 * (min 1 a * (n : ℝ) ^ ex γ k) := by ring
      _ ≤ c1 * (a ^ ex γ k * (n : ℝ) ^ ex γ k) := mul_le_mul_of_nonneg_left h1 hc1.le
      _ ≤ c1 * S n ^ ex γ k := mul_le_mul_of_nonneg_left hlo hc1.le
      _ ≤ _ := (h k).1
  · have h1 : b ^ ex γ k * (n : ℝ) ^ ex γ k ≤ max 1 b * (n : ℝ) ^ ex γ k :=
      mul_le_mul_of_nonneg_right hb'.2 hne
    calc wb lam S G γ n k ≤ c2 * S n ^ ex γ k := (h k).2
      _ ≤ c2 * (b ^ ex γ k * (n : ℝ) ^ ex γ k) := mul_le_mul_of_nonneg_left hhi hc2.le
      _ ≤ c2 * (max 1 b * (n : ℝ) ^ ex γ k) := mul_le_mul_of_nonneg_left h1 hc2.le
      _ = c2 * max 1 b * (n : ℝ) ^ ex γ k := by ring

/-- Positivity of `w̄_k`, eventually in `n`, for all `k`. -/
theorem wbar_pos_ev (St : Standing γ G a b lam S) :
    ∀ᶠ n : ℕ in atTop, ∀ k, 0 < wb lam S G γ n k := by
  filter_upwards [St.ev] with n hn k
  exact wbar_pos (by linarith [hn.2.2.2.2.1]) St.hG (by linarith [hn.2.1]) k

end bounds

/-! ### Part 1 of `thm:main-shells-martingale` and (U1): the closed form -/

section part1

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `thm:main-shells-uniform`, point (U1), "so `|λ_n^(δ^k) - 1| ≤ |λ_n - 1| → 0`
uniformly in `k`; this proves the uniform closed form": for every
`ε > 0`, for `n` large and every `k ≥ 0`,
`|w̄_k / (Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)) - 1| ≤ ε`. -/
theorem wbar_closed_unif (St : Standing γ G a b lam S) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k, |wb lam S G γ n k / cf S G γ n k - 1| ≤ ε := by
  intro ε hε
  filter_upwards [St.ev, St.hlam.eventually (Metric.closedBall_mem_nhds 1 hε)] with n hn hl k
  have hl0 : 0 < lam n := by linarith [hn.2.2.2.2.1]
  have hS0 : 0 < S n := by linarith [hn.2.1]
  have hcf : 0 < cf S G γ n k := by
    have := Real.rpow_pos_of_pos St.hG ((1 - (γ - 2) ^ k) / (1 - (γ - 2)))
    have := Real.rpow_pos_of_pos hS0 (ex γ k)
    simp only [cf]; positivity
  have hw : wb lam S G γ n k = lam n ^ ((γ - 2) ^ k) * cf S G γ n k := by
    simp only [wb, cf, ex]
    rw [wbar_closed hl0 St.hG hS0 (ne_of_lt St.d1)]; ring
  rw [hw, mul_div_assoc, div_self hcf.ne', mul_one]
  have hl' : |lam n - 1| ≤ ε := by
    rw [Real.dist_eq] at hl; exact hl
  exact (abs_rpow_pow_sub_one_le hl0.le St.d0 St.d1.le k).trans hl'

/-- `thm:main-shells-martingale`, part 1 ("Since `λ_n^(δ^k) → 1` for every
fixed `k`, part 1 follows"): for every fixed `k`,
`w̄_k ∼ Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)`. -/
theorem part1_equiv (St : Standing γ G a b lam S) (k : ℕ) :
    (fun n => wb lam S G γ n k) ~[atTop] (fun n => cf S G γ n k) := by
  apply isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [wbar_closed_unif St (ε / 2) (by linarith)] with n hn
  rw [Real.dist_eq, Pi.div_apply]
  linarith [hn k]

end part1

/-! ### Real-analysis helpers -/

section helpers

/-- `n^p → ∞` for `p > 0`. -/
lemma tendsto_nat_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop

/-- `n^e → 0` for `e < 0`. -/
lemma tendsto_nat_rpow_zero {e : ℝ} (he : e < 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (by linarith : 0 < -e)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

/-- `u/v ≤ (C₂/C₁) x^(p-q)` whenever `0 ≤ u ≤ C₂ x^p` and `v ≥ C₁ x^q`
(`x, C₁ > 0`, `C₂ ≥ 0`). -/
lemma div_le_rpow_sub {u v C1 C2 x p q : ℝ} (hx : 0 < x) (hC1 : 0 < C1) (hC2 : 0 ≤ C2)
    (hu : u ≤ C2 * x ^ p) (hv : C1 * x ^ q ≤ v) :
    u / v ≤ C2 / C1 * x ^ (p - q) := by
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have hv0 : 0 < v := lt_of_lt_of_le (mul_pos hC1 hxq) hv
  rw [div_le_iff₀ hv0]
  have he : C2 / C1 * x ^ (p - q) * (C1 * x ^ q) = C2 * x ^ p := by
    rw [Real.rpow_sub hx]; field_simp
  have hnn : 0 ≤ C2 / C1 * x ^ (p - q) := by
    have := Real.rpow_pos_of_pos hx (p - q); positivity
  calc u ≤ C2 * x ^ p := hu
    _ = C2 / C1 * x ^ (p - q) * (C1 * x ^ q) := he.symm
    _ ≤ C2 / C1 * x ^ (p - q) * v := mul_le_mul_of_nonneg_left hv hnn

/-- Absorption of a constant into a stretched exponential: for `A ≥ 0`,
`c > 0`, `0 < β₀` and `β < β₀`, eventually
`A exp(-c n^β₀) ≤ exp(-n^β)`. -/
lemma const_mul_exp_le {A c β₀ β : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hβ₀ : 0 < β₀)
    (hβ : β < β₀) :
    ∀ᶠ n : ℕ in atTop, A * exp (-(c * (n : ℝ) ^ β₀)) ≤ exp (-((n : ℝ) ^ β)) := by
  set β' := max β (β₀ / 2) with hβ'
  have hβ'0 : 0 < β' := lt_max_of_lt_right (by linarith)
  have hβ'1 : β' < β₀ := max_lt hβ (by linarith)
  have h1 := (tendsto_nat_rpow_zero (by linarith : β' - β₀ < 0)).eventually
    (ge_mem_nhds (by linarith : (0:ℝ) < c / 2))
  have h2 := (tendsto_nat_rpow_atTop hβ₀).eventually_ge_atTop (2 / c * Real.log (A + 1))
  filter_upwards [h1, h2, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)]
    with n h1 h2 hn
  have hn0 : (0:ℝ) < n := by linarith
  have hb1 : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn (le_max_left _ _)
  have hb2 : (n : ℝ) ^ β' ≤ c / 2 * (n : ℝ) ^ β₀ := by
    have : (n : ℝ) ^ β' = (n : ℝ) ^ (β' - β₀) * (n : ℝ) ^ β₀ := by
      rw [← Real.rpow_add hn0]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)
  have hlog : Real.log (A + 1) ≤ c / 2 * (n : ℝ) ^ β₀ := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ c / 2)
    rw [← mul_assoc, show c / 2 * (2 / c) = 1 by field_simp, one_mul] at this
    exact this
  calc A * exp (-(c * (n : ℝ) ^ β₀)) ≤ (A + 1) * exp (-(c * (n : ℝ) ^ β₀)) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = exp (Real.log (A + 1) - c * (n : ℝ) ^ β₀) := by
        rw [Real.exp_sub, Real.exp_log (by linarith), div_eq_mul_inv, Real.exp_neg]
    _ ≤ exp (-((n : ℝ) ^ β)) := Real.exp_le_exp.mpr (by linarith)

/-- `n^s exp(-n^β) → 0` for `β > 0` and any real `s`. -/
lemma tendsto_rpow_mul_exp_neg_rpow {s β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ s * exp (-((n : ℝ) ^ β))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / β) 1 one_pos).comp
    (tendsto_nat_rpow_atTop hβ)
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (0 : ℝ)] with n hn
  simp only [Function.comp_apply, neg_mul, one_mul]
  rw [← Real.rpow_mul hn, mul_div_cancel₀ _ hβ.ne']

end helpers

/-! ### Part 1 of `thm:main-shells-martingale`, observations "for later use" -/

section part1obs

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `thm:main-shells-martingale`, Part 1: "`w̄_j / w̄_k → 0` whenever
`j < k`" (the exponents `1 - δ^(j+1)/2` are strictly increasing). -/
theorem wbar_ratio_tendsto_zero (St : Standing γ G a b lam S) {j k : ℕ} (hjk : j < k) :
    Tendsto (fun n => wb lam S G γ n j / wb lam S G γ n k) atTop (𝓝 0) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := wbar_bounds_n St
  have hlim := (tendsto_nat_rpow_zero
    (by linarith [ex_strict St.d0 St.d1 hjk] : ex γ j - ex γ k < 0)).const_mul (C2 / C1)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [wbar_pos_ev St] with n hp
    exact (div_pos (hp j) (hp k)).le
  · filter_upwards [h, St.ev] with n h hn
    exact div_le_rpow_sub (by linarith [hn.1]) hC1 hC2.le (h j).2 (h k).1

/-- `thm:main-shells-martingale`, Part 1: "`w̄_k / S → 0`" for every
fixed `k`. -/
theorem wbar_div_S_tendsto_zero (St : Standing γ G a b lam S) (k : ℕ) :
    Tendsto (fun n => wb lam S G γ n k / S n) atTop (𝓝 0) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := wbar_bounds_n St
  have hlt : ex γ k < 1 := by
    have := pow_pos St.d0 (k + 1); simp only [ex]; linarith
  have hlim := (tendsto_nat_rpow_zero (by linarith : ex γ k - 1 < 0)).const_mul (C2 / a)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [wbar_pos_ev St, St.ev] with n hp hn
    exact (div_pos (hp k) (by linarith [hn.2.1])).le
  · filter_upwards [h, St.ev] with n h hn
    have hv : a * (n : ℝ) ^ (1 : ℝ) ≤ S n := by rw [Real.rpow_one]; exact hn.2.2.1
    exact div_le_rpow_sub (by linarith [hn.1]) St.ha hC2.le (h k).2 hv

/-- `thm:main-shells-martingale`, Part 1, display `eqn:beta-exponent`:
`w̄_{k+1} / w_max = Θ(n^β_k)` with `β_k = 1 - δ^(k+2)/2 - 1/(γ-1)`, in
the explicit form: there are `0 < C₁ ≤ C₂` with
`C₁ n^β_k ≤ w̄_{k+1}/w_max ≤ C₂ n^β_k` for all `k`, eventually in `n`. -/
theorem beta_exponent_theta (St : Standing γ G a b lam S) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ ∀ᶠ n : ℕ in atTop, ∀ k,
      C1 * (n : ℝ) ^ (1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1))
          ≤ wb lam S G γ n (k + 1) / wmax γ n ∧
        wb lam S G γ n (k + 1) / wmax γ n
          ≤ C2 * (n : ℝ) ^ (1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1)) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := wbar_bounds_n St
  refine ⟨C1, C2, hC1, hC2, ?_⟩
  filter_upwards [h, St.ev] with n h hn k
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hw : 0 < wmax γ n := Real.rpow_pos_of_pos hn0 _
  have he : (1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1)) = ex γ (k + 1) - 1 / (γ - 1) := by
    simp only [ex]
  rw [he, Real.rpow_sub hn0]
  constructor
  · rw [le_div_iff₀ hw]
    calc C1 * ((n : ℝ) ^ ex γ (k + 1) / (n : ℝ) ^ (1 / (γ - 1))) * wmax γ n
        = C1 * (n : ℝ) ^ ex γ (k + 1) := by simp only [wmax]; field_simp
      _ ≤ _ := (h (k + 1)).1
  · rw [div_le_iff₀ hw]
    calc wb lam S G γ n (k + 1) ≤ C2 * (n : ℝ) ^ ex γ (k + 1) := (h (k + 1)).2
      _ = C2 * ((n : ℝ) ^ ex γ (k + 1) / (n : ℝ) ^ (1 / (γ - 1))) * wmax γ n := by
          simp only [wmax]; field_simp

/-- `thm:main-shells-martingale`, Part 3, the Chernoff-exponent comparison
"`w̄_k ≥ w̄_{k+1}/w_max` eventually, both sides being powers of `n`", in
the stronger uniform form of point (U4) of `thm:main-shells-uniform`
("`w̄_k w_max / w̄_{k+1} → ∞`", display before (U5)): for every `M`,
for `n` large and every `k ≥ 0`, `M w̄_{k+1} ≤ w̄_k w_max`. -/
theorem U4_ratio_unif (St : Standing γ G a b lam S) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k,
      M * wb lam S G γ n (k + 1) ≤ wb lam S G γ n k * wmax γ n := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := wbar_bounds_n St
  set δ := γ - 2 with hδ
  have hu := u4_exponent St.h2 St.h3
  set η := 1 / (γ - 1) - δ * (1 - δ) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith [hu.1, hu.2]
  have hev := (tendsto_nat_rpow_atTop hη0).eventually_ge_atTop (|M| * C2 / C1)
  filter_upwards [h, St.ev, wbar_pos_ev St, hev] with n h hn hp hev k
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hgap : η ≤ ex γ k + 1 / (γ - 1) - ex γ (k + 1) := by
    have hp1 : δ ^ (k + 1) ≤ δ := by
      simpa using pow_le_pow_of_le_one St.d0.le St.d1.le (by omega : 1 ≤ k + 1)
    have : δ ^ (k + 1) * (1 - δ) ≤ δ * (1 - δ) :=
      mul_le_mul_of_nonneg_right hp1 (by linarith [St.d1])
    have h2 : δ ^ (k + 1 + 1) = δ ^ (k + 1) * δ := pow_succ _ _
    simp only [ex, hη, ← hδ, h2]; nlinarith
  have hpow : (n : ℝ) ^ η ≤ (n : ℝ) ^ (ex γ k + 1 / (γ - 1) - ex γ (k + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hn.1 hgap
  have hM : |M| * C2 ≤ C1 * (n : ℝ) ^ η := by
    rw [div_le_iff₀ hC1] at hev; linarith
  have hsplit : (n : ℝ) ^ ex γ k * wmax γ n
      = (n : ℝ) ^ (ex γ k + 1 / (γ - 1) - ex γ (k + 1)) * (n : ℝ) ^ ex γ (k + 1) := by
    simp only [wmax]; rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; ring_nf
  have hex1 : 0 ≤ (n : ℝ) ^ ex γ (k + 1) := Real.rpow_nonneg hn0.le _
  have hw : 0 ≤ wmax γ n := Real.rpow_nonneg hn0.le _
  calc M * wb lam S G γ n (k + 1) ≤ |M| * wb lam S G γ n (k + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (hp (k + 1)).le
    _ ≤ |M| * (C2 * (n : ℝ) ^ ex γ (k + 1)) :=
        mul_le_mul_of_nonneg_left (h (k + 1)).2 (abs_nonneg M)
    _ = |M| * C2 * (n : ℝ) ^ ex γ (k + 1) := by ring
    _ ≤ C1 * (n : ℝ) ^ η * (n : ℝ) ^ ex γ (k + 1) := mul_le_mul_of_nonneg_right hM hex1
    _ ≤ C1 * (n : ℝ) ^ (ex γ k + 1 / (γ - 1) - ex γ (k + 1)) * (n : ℝ) ^ ex γ (k + 1) := by
        gcongr
    _ = C1 * (n : ℝ) ^ ex γ k * wmax γ n := by rw [mul_assoc, ← hsplit]; ring
    _ ≤ wb lam S G γ n k * wmax γ n := mul_le_mul_of_nonneg_right (h k).1 hw

/-- `thm:main-shells-martingale`, Part 3: "the conditional probability ...
is at most `2 exp(-ε̂² w̄_k/6) ≤ 2 exp(-ε̂² w̄_{k+1}/(6 w_max))` (the last
inequality for `n` large)", uniformly in `k`. -/
theorem chernoff_compare_ev (St : Standing γ G a b lam S) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k,
      2 * exp (-(ε ^ 2 * wb lam S G γ n k / 6))
        ≤ 2 * exp (-(ε ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n))) := by
  filter_upwards [U4_ratio_unif St 1, St.ev] with n h hn k
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hw : 0 < wmax γ n := Real.rpow_pos_of_pos hn0 _
  have h1 : wb lam S G γ n (k + 1) / wmax γ n ≤ wb lam S G γ n k := by
    rw [div_le_iff₀ hw]; linarith [h k]
  have h2 : ε ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)
      = ε ^ 2 / 6 * (wb lam S G γ n (k + 1) / wmax γ n) := by field_simp
  have h3 : ε ^ 2 * wb lam S G γ n k / 6 = ε ^ 2 / 6 * wb lam S G γ n k := by ring
  rw [h2, h3]
  have : ε ^ 2 / 6 * (wb lam S G γ n (k + 1) / wmax γ n) ≤ ε ^ 2 / 6 * wb lam S G γ n k :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  gcongr

end part1obs

/-! ### Corollary `cor:main-shells-growth` -/

section growth

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `S_n → ∞`. -/
lemma Standing.S_tendsto (St : Standing γ G a b lam S) : Tendsto S atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop St.ha)
  filter_upwards [St.hS] with n hn using hn.1

/-- `1/√S_n → 0`. -/
lemma Standing.inv_sqrt_S (St : Standing γ G a b lam S) :
    Tendsto (fun n => 1 / Real.sqrt (S n)) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp St.S_tendsto)
  simpa [Function.comp_def, one_div] using this

/-- `cor:main-shells-growth`, the ratio of consecutive `w̄`'s:
`w̄_{k+1}/w̄_k = Θ(n^(δ^(k+1)(1-δ)/2))`, in explicit form and uniformly
in `k`: eventually `c n^(δ^(k+1)(1-δ)/2) ≤ w̄_{k+1}/w̄_k ≤ C n^(δ^(k+1)(1-δ)/2)`. -/
theorem wbar_step_theta (St : Standing γ G a b lam S) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k,
      c * (n : ℝ) ^ ((γ - 2) ^ (k + 1) * (1 - (γ - 2)) / 2)
          ≤ wb lam S G γ n (k + 1) / wb lam S G γ n k ∧
        wb lam S G γ n (k + 1) / wb lam S G γ n k
          ≤ C * (n : ℝ) ^ ((γ - 2) ^ (k + 1) * (1 - (γ - 2)) / 2) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := wbar_bounds_n St
  refine ⟨C1 / C2, C2 / C1, by positivity, by positivity, ?_⟩
  filter_upwards [h, St.ev, wbar_pos_ev St] with n h hn hp k
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have he : (γ - 2) ^ (k + 1) * (1 - (γ - 2)) / 2 = ex γ (k + 1) - ex γ k := by
    simp only [ex]; ring
  rw [he]
  constructor
  · rw [le_div_iff₀ (hp k)]
    have hd : 0 ≤ C1 / C2 * (n : ℝ) ^ (ex γ (k + 1) - ex γ k) := by
      have := Real.rpow_pos_of_pos hn0 (ex γ (k + 1) - ex γ k); positivity
    calc C1 / C2 * (n : ℝ) ^ (ex γ (k + 1) - ex γ k) * wb lam S G γ n k
        ≤ C1 / C2 * (n : ℝ) ^ (ex γ (k + 1) - ex γ k) * (C2 * (n : ℝ) ^ ex γ k) :=
          mul_le_mul_of_nonneg_left (h k).2 hd
      _ = C1 * (n : ℝ) ^ ex γ (k + 1) := by
          rw [Real.rpow_sub hn0]; field_simp
      _ ≤ _ := (h (k + 1)).1
  · exact div_le_rpow_sub hn0 hC1 hC2.le (h (k + 1)).2 (h k).1

/-- `cor:main-shells-growth`: for every fixed `k ≥ 0`,
`E|V(k)| = o(E|V(k+1)|)`.  Hypotheses: part 3 of
`thm:main-shells-martingale` in the form `E|V(k+1)| ∼ w̄_k` for every
`k`, and, for `k = 0`, `0 ≤ E|V(0)| = |C̄_n| ≤ w̄_0/√S` (every vertex of
the certified clique has weight at least `√S`, `imax_le_weight_div`). -/
theorem cor_growth (St : Standing γ G a b lam S) (EV : ℕ → ℕ → ℝ)
    (hEV : ∀ k, (fun n => EV n (k + 1)) ~[atTop] fun n => wb lam S G γ n k)
    (hEV0 : ∀ᶠ n in atTop, 0 ≤ EV n 0 ∧ EV n 0 ≤ wb lam S G γ n 0 / Real.sqrt (S n))
    (k : ℕ) : (fun n => EV n k) =o[atTop] fun n => EV n (k + 1) := by
  rcases k with _ | k
  · -- `k = 0`: `E|V(0)| ≤ w̄_0/√S = o(w̄_0)` and `w̄_0 ∼ E|V(1)|`
    refine IsLittleO.trans_isBigO ?_ (hEV 0).symm.isBigO
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [hEV0, St.inv_sqrt_S.eventually (ge_mem_nhds hc), wbar_pos_ev St, St.ev]
      with n h0 hs hp hn
    have hS0 : 0 < Real.sqrt (S n) := Real.sqrt_pos.mpr (by linarith [hn.2.1])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0.1, abs_of_pos (hp 0)]
    calc EV n 0 ≤ wb lam S G γ n 0 / Real.sqrt (S n) := h0.2
      _ = 1 / Real.sqrt (S n) * wb lam S G γ n 0 := by ring
      _ ≤ c * wb lam S G γ n 0 := mul_le_mul_of_nonneg_right hs (hp 0).le
  · -- `k ≥ 1`: `E|V(k)| ∼ w̄_{k-1} = o(w̄_k)` and `w̄_k ∼ E|V(k+1)|`
    have ho : (fun n => wb lam S G γ n k) =o[atTop] fun n => wb lam S G γ n (k + 1) := by
      rw [isLittleO_iff_tendsto']
      · exact wbar_ratio_tendsto_zero St (Nat.lt_succ_self k)
      · filter_upwards [wbar_pos_ev St] with n hp h0
        exact absurd h0 (hp (k + 1)).ne'
    exact (hEV k).isBigO.trans_isLittleO (ho.trans_isBigO (hEV (k + 1)).symm.isBigO)

/-- `cor:main-shells-growth`, the proof: for `k ≥ 1` the ratio
`E|V(k+1)| / E|V(k)|` is `Θ(n^(δ^k(1-δ)/2))` (stated with `k+1` in place
of `k`), given `E|V(j+1)| ∼ w̄_j` for every `j`. -/
theorem cor_growth_theta (St : Standing γ G a b lam S) (EV : ℕ → ℕ → ℝ)
    (hEV : ∀ k, (fun n => EV n (k + 1)) ~[atTop] fun n => wb lam S G γ n k) (k : ℕ) :
    (fun n => EV n (k + 2) / EV n (k + 1)) =Θ[atTop]
      fun n => (n : ℝ) ^ ((γ - 2) ^ (k + 1) * (1 - (γ - 2)) / 2) := by
  have h1 : (fun n => EV n (k + 2) / EV n (k + 1)) ~[atTop]
      fun n => wb lam S G γ n (k + 1) / wb lam S G γ n k :=
    (hEV (k + 1)).div (hEV k)
  refine h1.isTheta.trans ?_
  obtain ⟨c, C, hc, hC, h⟩ := wbar_step_theta St
  constructor
  · refine IsBigO.of_bound C ?_
    filter_upwards [h, wbar_pos_ev St, St.ev] with n h hp hn
    have hn0 : (0:ℝ) < n := by linarith [hn.1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (hp _) (hp _)),
      abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    exact (h k).2
  · refine IsBigO.of_bound (1 / c) ?_
    filter_upwards [h, wbar_pos_ev St, St.ev] with n h hp hn
    have hn0 : (0:ℝ) < n := by linarith [hn.1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (hp _) (hp _)),
      abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
    have := (h k).1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
    linarith

end growth

/-! ### Part 3 of `thm:main-shells-martingale`: corrections and summation -/

section part3

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `thm:main-shells-martingale`, Part 3, "Finally, on `Ω_k` the correction
terms satisfy, for `n` large, `R_k ≤ 2 Σ_{j<k} w̄_j ≤ ε̂ w̄_{k+1}`",
"because each of the finitely many ratios `w̄_j/w̄_{k+1}` tends to `0`
(proved in Part 1)": for fixed `k` and `ε̂ > 0`, eventually
`2 Σ_{j<k} w̄_j ≤ ε̂ w̄_{k+1}`. -/
theorem corrections_R (St : Standing γ G a b lam S) {εh : ℝ} (hε : 0 < εh) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2 * ∑ j ∈ range k, wb lam S G γ n j ≤ εh * wb lam S G γ n (k + 1) := by
  have hlim : Tendsto (fun n => 2 * ∑ j ∈ range k, wb lam S G γ n j / wb lam S G γ n (k + 1))
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (range k) fun j hj =>
      wbar_ratio_tendsto_zero (G := G) St (Nat.lt_succ_of_lt (mem_range.mp hj))
    simpa using this.const_mul 2
  filter_upwards [hlim.eventually (ge_mem_nhds hε), wbar_pos_ev St] with n h hp
  rw [← sum_div, mul_div_assoc', div_le_iff₀ (hp (k + 1))] at h
  exact h

/-- `thm:main-shells-martingale`, Part 3, the second correction:
"`R'_k ≤ |B(k-1)| ≤ |C̄_n| + 2 Σ_{0<j<k} w̄_{j-1} ≤ ε̂ w̄_k`", because
`|C̄_n|/w̄_k → 0` (here from `|C̄_n| ≤ w̄_0/√S`) and the finitely many
ratios `w̄_{j-1}/w̄_k` tend to `0`: for fixed `k` and `ε̂ > 0`,
eventually, for every `i_max ≤ w̄_0/√S`,
`i_max + 2 Σ_{j ∈ [1,k)} w̄_{j-1} ≤ ε̂ w̄_k`. -/
theorem corrections_R' (St : Standing γ G a b lam S) {εh : ℝ} (hε : 0 < εh) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ imax : ℝ, imax ≤ wb lam S G γ n 0 / Real.sqrt (S n) →
      imax + 2 * ∑ j ∈ Ico 1 k, wb lam S G γ n (j - 1) ≤ εh * wb lam S G γ n k := by
  obtain ⟨C1, C2, hC1, hC2, hb⟩ := wbar_bounds_n St
  -- `w̄_0/(√S w̄_k) ≤ (C₂/C₁)/√S → 0`
  have h0 : Tendsto (fun n => wb lam S G γ n 0 / Real.sqrt (S n) / wb lam S G γ n k)
      atTop (𝓝 0) := by
    have hlim := St.inv_sqrt_S.const_mul (C2 / C1)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [wbar_pos_ev St, St.ev] with n hp hn
      have : 0 < Real.sqrt (S n) := Real.sqrt_pos.mpr (by linarith [hn.2.1])
      exact div_nonneg (div_nonneg (hp 0).le this.le) (hp k).le
    · filter_upwards [wbar_pos_ev St, St.ev, hb] with n hp hn hb
      have hn0 : (0:ℝ) < n := by linarith [hn.1]
      have hsq : 0 < Real.sqrt (S n) := Real.sqrt_pos.mpr (by linarith [hn.2.1])
      have hr := div_le_rpow_sub hn0 hC1 hC2.le (hb 0).2 (hb k).1
      have hle : (n : ℝ) ^ (ex γ 0 - ex γ k) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn.1
          (by linarith [ex_mono St.d0 St.d1 (Nat.zero_le k)])
      have hr' : wb lam S G γ n 0 / wb lam S G γ n k ≤ C2 / C1 := by
        have : C2 / C1 * (n : ℝ) ^ (ex γ 0 - ex γ k) ≤ C2 / C1 * 1 :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        linarith
      calc wb lam S G γ n 0 / Real.sqrt (S n) / wb lam S G γ n k
          = wb lam S G γ n 0 / wb lam S G γ n k * (1 / Real.sqrt (S n)) := by ring
        _ ≤ C2 / C1 * (1 / Real.sqrt (S n)) :=
          mul_le_mul_of_nonneg_right hr' (by positivity)
  have hs : Tendsto (fun n => 2 * ∑ j ∈ Ico 1 k, wb lam S G γ n (j - 1) / wb lam S G γ n k)
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Ico 1 k) fun j hj =>
      wbar_ratio_tendsto_zero (G := G) St
        (by have := (mem_Ico.mp hj); omega : j - 1 < k)
    simpa using this.const_mul 2
  have hsum := h0.add hs
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually (ge_mem_nhds hε), wbar_pos_ev St] with n h hp imax hi
  rw [← sum_div, mul_div_assoc', ← add_div, div_le_iff₀ (hp k)] at h
  linarith

/-- `thm:main-shells-martingale`, end of Part 3: "Summing
`eqn:good-event-bound` over `k < K` and using `eqn:beta-exponent`, for
every `β < 1 - δ²/2 - 1/(γ-1)` we have
`4 Σ_{k<K} exp(-ε̂² w̄_{k+1}/(6 w_max)) = O(exp(-n^β))`", in the stronger
form: eventually the sum is at most `exp(-n^β)`. -/
theorem tail_sum_fixed (St : Standing γ G a b lam S) (K : ℕ) {εh : ℝ} (hε : 0 < εh)
    {β : ℝ} (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ range K, 4 * exp (-(εh ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)))
        ≤ exp (-((n : ℝ) ^ β)) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := beta_exponent_theta St
  set β₀ := 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1) with hβ₀
  have hβ₀0 : 0 < β₀ := (beta_exponent_ge St.h2 St.h3 0).2
  have hc : 0 < εh ^ 2 * C1 / 6 := by positivity
  filter_upwards [h, St.ev, const_mul_exp_le (A := 4 * K) (by positivity) hc hβ₀0 hβ] with
    n h hn habs
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hw : 0 < wmax γ n := Real.rpow_pos_of_pos hn0 _
  have hterm : ∀ k ∈ range K,
      4 * exp (-(εh ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)))
        ≤ 4 * exp (-(εh ^ 2 * C1 / 6 * (n : ℝ) ^ β₀)) := by
    intro k _
    have hk := (h k).1
    have hge := (beta_exponent_ge St.h2 St.h3 k).1
    have hpow : (n : ℝ) ^ β₀ ≤ (n : ℝ) ^ (1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hn.1 hge
    have h1 : C1 * (n : ℝ) ^ β₀ ≤ wb lam S G γ n (k + 1) / wmax γ n :=
      (mul_le_mul_of_nonneg_left hpow hC1.le).trans hk
    have h2 : εh ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)
        = εh ^ 2 / 6 * (wb lam S G γ n (k + 1) / wmax γ n) := by field_simp
    have h3 : εh ^ 2 / 6 * (C1 * (n : ℝ) ^ β₀)
        ≤ εh ^ 2 / 6 * (wb lam S G γ n (k + 1) / wmax γ n) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : εh ^ 2 * C1 / 6 * (n : ℝ) ^ β₀ = εh ^ 2 / 6 * (C1 * (n : ℝ) ^ β₀) := by ring
    rw [h2, h4]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  calc ∑ k ∈ range K, 4 * exp (-(εh ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)))
      ≤ ∑ k ∈ range K, 4 * exp (-(εh ^ 2 * C1 / 6 * (n : ℝ) ^ β₀)) := sum_le_sum hterm
    _ = 4 * K * exp (-(εh ^ 2 * C1 / 6 * (n : ℝ) ^ β₀)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := habs

/-- `thm:main-shells-martingale`, Part 3 conclusion (part 2 of the
statement): if `p_n(k) = P[Ω_k^c]` satisfies `p_n(0) = 0` and the one-step
bound `eqn:good-event-bound`
`p_n(k+1) ≤ p_n(k) + 4 exp(-ε̂² w̄_{k+1}/(6 w_max))` for `n` large
(conditional Chernoff bound + union bound: hypotheses), then for every
`β < 1 - δ²/2 - 1/(γ-1)`, `P[Ω_K^c] ≤ exp(-n^β)` for `n` large, and in
particular `P[Ω_K^c] = O(exp(-n^β))`. -/
theorem part2_tail (St : Standing γ G a b lam S) (K : ℕ) {εh : ℝ} (hε : 0 < εh)
    (p : ℕ → ℕ → ℝ) (hp0 : ∀ᶠ n in atTop, p n 0 = 0)
    (hstep : ∀ k < K, ∀ᶠ n in atTop,
      p n (k + 1) ≤ p n k + 4 * exp (-(εh ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n))))
    {β : ℝ} (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    (∀ᶠ n : ℕ in atTop, p n K ≤ exp (-((n : ℝ) ^ β))) ∧
      ((∀ᶠ n in atTop, 0 ≤ p n K) → (fun n => p n K) =O[atTop] fun n => exp (-((n : ℝ) ^ β))) := by
  have hall : ∀ᶠ n in atTop, ∀ k ∈ range K,
      p n (k + 1) ≤ p n k + 4 * exp (-(εh ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n))) :=
    (eventually_all_finset (range K)).2 fun k hk => hstep k (mem_range.mp hk)
  have h1 : ∀ᶠ n : ℕ in atTop, p n K ≤ exp (-((n : ℝ) ^ β)) := by
    filter_upwards [hp0, hall, tail_sum_fixed St K hε hβ] with n h0 hall ht
    exact (good_event_sum (p n) _ K h0 fun k hk => hall k (mem_range.mpr hk)).trans ht
  refine ⟨h1, fun hnn => IsBigO.of_bound 1 ?_⟩
  filter_upwards [h1, hnn] with n h1 hnn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos (exp_pos _), one_mul]
  exact h1

end part3

/-! ### Part 4 of `thm:main-shells-martingale`: back to expectations -/

section part4

/-- `thm:main-shells-martingale`, Part 4, the one-`n` estimate: if
`0 ≤ X ≤ S` almost surely, `0 ≤ a ≤ S` and `ε ≥ 0`, then
`|E[X] - a| ≤ ε a + S · P[|X - a| > ε a]`. -/
theorem abs_expect_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {S a ε : ℝ}
    (ha : 0 ≤ a) (haS : a ≤ S) (hε : 0 ≤ ε) (hXS : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ S) :
    |∫ ω, X ω ∂μ - a| ≤ ε * a + S * μ.real {ω | ε * a < |X ω - a|} := by
  set s := {ω | ε * a < |X ω - a|} with hs
  have hsm : MeasurableSet s :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX.sub_const a))
  have hint : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable S ?_
    filter_upwards [hXS] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  have hS0 : 0 ≤ S := ha.trans haS
  have h1 : ∫ ω, X ω ∂μ - a = ∫ ω, (X ω - a) ∂μ := by
    rw [integral_sub hint (integrable_const a), integral_const, probReal_univ, one_smul]
  have hpt : ∀ᵐ ω ∂μ, |X ω - a| ≤ ε * a + s.indicator (fun _ => S) ω := by
    filter_upwards [hXS] with ω h
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      have : |X ω - a| ≤ S := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
      have : 0 ≤ ε * a := mul_nonneg hε ha
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      simp only [hs, Set.mem_ofPred_eq, not_lt] at hω
      exact hω
  rw [h1]
  calc |∫ ω, (X ω - a) ∂μ| ≤ ∫ ω, |X ω - a| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε * a + s.indicator (fun _ => S) ω) ∂μ := by
        refine integral_mono_ae ?_ ?_ hpt
        · exact (hint.sub (integrable_const a)).abs
        · exact (integrable_const _).add ((integrable_const S).indicator hsm)
    _ = ε * a + S * μ.real s := by
        rw [integral_add (integrable_const _) ((integrable_const S).indicator hsm),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hsm,
          smul_eq_mul]; ring

/-- `thm:main-shells-martingale`, Part 4 ("Since `0 ≤ W_k ≤ S`
deterministically, ... gives `E|V(k+1)| ∼ w̄_k ∼ E[W_k]`"), the generic
measure-theoretic lemma: on probability spaces `(Ω_n, μ_n)`, if
`0 ≤ X_n ≤ S_n` a.s., `0 < a_n ≤ S_n` eventually, and for every `ε > 0`
`P[|X_n - a_n| > ε a_n] ≤ p_n(ε)` eventually with `p_n(ε) S_n / a_n → 0`,
then `E[X_n] ∼ a_n`. -/
theorem expect_equiv_of_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n)) (S a : ℕ → ℝ) (p : ℝ → ℕ → ℝ)
    (hXS : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), 0 ≤ X n ω ∧ X n ω ≤ S n)
    (ha : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ S n)
    (htail : ∀ ε > 0, ∀ᶠ n in atTop, (μ n).real {ω | ε * a n < |X n ω - a n|} ≤ p ε n)
    (hp : ∀ ε > 0, Tendsto (fun n => p ε n * S n / a n) atTop (𝓝 0)) :
    (fun n => ∫ ω, X n ω ∂(μ n)) ~[atTop] a := by
  rw [IsEquivalent, isLittleO_iff]
  intro c hc
  filter_upwards [hXS, ha, htail (c / 2) (by linarith),
    (hp (c / 2) (by linarith)).eventually (ge_mem_nhds (by linarith : (0:ℝ) < c / 2))]
    with n hXS ha ht hp
  have hS0 : 0 ≤ S n := ha.1.le.trans ha.2
  have hmain := abs_expect_sub_le (μ n) (hX n) ha.1.le ha.2 (ε := c / 2) (by linarith) hXS
  rw [div_le_iff₀ ha.1] at hp
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha.1]
  have : S n * (μ n).real {ω | c / 2 * a n < |X n ω - a n|} ≤ S n * p (c / 2) n :=
    mul_le_mul_of_nonneg_left ht hS0
  nlinarith

end part4

/-! ### Part 4, concrete: `E[W_k] ∼ w̄_k` and `E|V(k+1)| ∼ w̄_k` -/

section part4concrete

variable {γ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `thm:main-shells-martingale`, Part 4: "The last term is
`O(n exp(-n^β)) = o(w̄_k)`": for `β > 0`, any `T_n` with `0 ≤ T_n ≤ B n`
(here `T = S` or `T = n`) and every fixed `k`,
`exp(-n^β) T_n / w̄_k → 0`. -/
theorem exp_tail_div_wbar (St : Standing γ G a b lam S) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (T : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hT : ∀ᶠ n in atTop, 0 ≤ T n ∧ T n ≤ B * n) :
    Tendsto (fun n : ℕ => exp (-((n : ℝ) ^ β)) * T n / wb lam S G γ n k) atTop (𝓝 0) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := wbar_bounds_n St
  have hlim := (tendsto_rpow_mul_exp_neg_rpow (s := 1 / 2) hβ).const_mul (B / C1)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [wbar_pos_ev St, hT] with n hp hT
    exact div_nonneg (mul_nonneg (exp_pos _).le hT.1) (hp k).le
  · filter_upwards [wbar_pos_ev St, hT, h, St.ev] with n hp hT h hn
    have hn0 : (0:ℝ) < n := by linarith [hn.1]
    have hhalf : C1 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ wb lam S G γ n k := by
      refine le_trans ?_ (h k).1
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn.1 (ex_mem St.d0 St.d1 k).1) hC1.le
    rw [div_le_iff₀ (hp k)]
    have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
      rw [← Real.rpow_add hn0]; norm_num
    have he := (exp_pos (-((n : ℝ) ^ β))).le
    have hr := Real.rpow_nonneg hn0.le (1 / 2 : ℝ)
    calc exp (-((n : ℝ) ^ β)) * T n ≤ exp (-((n : ℝ) ^ β)) * (B * n) :=
          mul_le_mul_of_nonneg_left hT.2 he
      _ = B / C1 * ((n : ℝ) ^ (1 / 2 : ℝ) * exp (-((n : ℝ) ^ β))) *
            (C1 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
          have hBn : B * (n : ℝ) = B * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [hsq]
          rw [hBn]; field_simp
      _ ≤ B / C1 * ((n : ℝ) ^ (1 / 2 : ℝ) * exp (-((n : ℝ) ^ β))) * wb lam S G γ n k :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- `w̄_k ≤ S` and `w̄_k ≤ n`, eventually, for fixed `k`. -/
theorem wbar_le_S_n (St : Standing γ G a b lam S) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, wb lam S G γ n k ≤ S n ∧ wb lam S G γ n k ≤ n := by
  filter_upwards [(wbar_div_S_tendsto_zero St k).eventually
    (ge_mem_nhds (by have := St.hb; positivity : (0:ℝ) < min 1 (1 / b))), St.ev] with n h hn
  have hS0 : 0 < S n := by linarith [hn.2.1]
  rw [div_le_iff₀ hS0] at h
  have hm1 : min 1 (1 / b) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (1 / b) ≤ 1 / b := min_le_right _ _
  constructor
  · nlinarith
  · have : min 1 (1 / b) * S n ≤ 1 / b * (b * n) :=
      mul_le_mul hm2 hn.2.2.2.1 hS0.le (by have := St.hb; positivity)
    rw [← mul_assoc, one_div_mul_cancel St.hb.ne', one_mul] at this
    linarith

/-- `thm:main-shells-martingale`, part 3 (Part 4 of the proof), for the
shell weight: if `0 ≤ W_k ≤ S` a.s. and (part 2) for some `β > 0` and
every `ε > 0`, `P[|W_k - w̄_k| > ε w̄_k] ≤ exp(-n^β)` for `n` large, then
`E[W_k] ∼ Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)`. -/
theorem part3_expect_W (St : Standing γ G a b lam S) (k : ℕ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    (hXS : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), 0 ≤ X n ω ∧ X n ω ≤ S n) {β : ℝ} (hβ : 0 < β)
    (htail : ∀ ε > 0, ∀ᶠ n in atTop,
      (μ n).real {ω | ε * wb lam S G γ n k < |X n ω - wb lam S G γ n k|}
        ≤ exp (-((n : ℝ) ^ β))) :
    (fun n => ∫ ω, X n ω ∂(μ n)) ~[atTop] fun n => cf S G γ n k := by
  refine IsEquivalent.trans ?_ (part1_equiv St k)
  refine expect_equiv_of_tail μ X hX S (fun n => wb lam S G γ n k)
    (fun _ (n : ℕ) => exp (-((n : ℝ) ^ β))) hXS ?_ htail ?_
  · filter_upwards [wbar_pos_ev St, wbar_le_S_n St k] with n hp h using ⟨hp k, h.1⟩
  · intro ε _
    refine exp_tail_div_wbar St hβ k S St.hb.le ?_
    filter_upwards [St.ev] with n hn using ⟨by linarith [hn.2.1], hn.2.2.2.1⟩

/-- `thm:main-shells-martingale`, part 3 (Part 4 of the proof), for the
shell size: if `0 ≤ |V(k+1)| ≤ n` a.s. and (part 2)
`P[||V(k+1)| - w̄_k| > ε w̄_k] ≤ exp(-n^β)` for `n` large, for some
`β > 0` and every `ε > 0`, then `E|V(k+1)| ∼ w̄_k`; combined with
`part3_expect_W`, `E|V(k+1)| ∼ E[W_k]`. -/
theorem part3_expect_V (St : Standing γ G a b lam S) (k : ℕ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Y : ∀ n, Ω n → ℝ) (hY : ∀ n, Measurable (Y n))
    (hYn : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), 0 ≤ Y n ω ∧ Y n ω ≤ n) {β : ℝ} (hβ : 0 < β)
    (htail : ∀ ε > 0, ∀ᶠ n in atTop,
      (μ n).real {ω | ε * wb lam S G γ n k < |Y n ω - wb lam S G γ n k|}
        ≤ exp (-((n : ℝ) ^ β))) :
    (fun n => ∫ ω, Y n ω ∂(μ n)) ~[atTop] fun n => wb lam S G γ n k := by
  refine expect_equiv_of_tail μ Y hY (fun n => (n : ℝ)) (fun n => wb lam S G γ n k)
    (fun _ (n : ℕ) => exp (-((n : ℝ) ^ β))) hYn ?_ htail ?_
  · filter_upwards [wbar_pos_ev St, wbar_le_S_n St k] with n hp h using ⟨hp k, h.2⟩
  · intro ε _
    refine exp_tail_div_wbar St hβ k (fun n => (n : ℝ)) zero_le_one ?_
    filter_upwards with n using ⟨Nat.cast_nonneg n, by rw [one_mul]⟩

/-- `thm:main-shells-martingale`, part 3, second display:
`E|V(k+1)| ∼ E[W_k]`, from `E|V(k+1)| ∼ w̄_k`, `E[W_k] ∼ cf_k` and
`w̄_k ∼ cf_k` (part 1). -/
theorem part3_V_equiv_W (St : Standing γ G a b lam S) (k : ℕ) (EV EW : ℕ → ℝ)
    (hV : EV ~[atTop] fun n => wb lam S G γ n k) (hW : EW ~[atTop] fun n => cf S G γ n k) :
    EV ~[atTop] EW :=
  hV.trans ((part1_equiv St k).trans hW.symm)

end part4concrete

/-! ### The horizon `K(n)` of `thm:main-shells-uniform` -/

section horizon

/-- The horizon `K(n) = ⌊(1-ξ) log log n / log(1/δ)⌋` of
`thm:main-shells-uniform` (`δ = γ - 2`). -/
noncomputable def Khor (γ ξ : ℝ) (n : ℕ) : ℕ :=
  ⌊(1 - ξ) * Real.log (Real.log n) / Real.log (1 / (γ - 2))⌋₊

lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_loglog_nat : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_nat

lemma tendsto_logpow {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => Real.log n ^ ξ) atTop atTop :=
  (tendsto_rpow_atTop hξ).comp tendsto_log_nat

variable {γ ξ : ℝ}

lemma log_inv_delta_pos (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) : 0 < Real.log (1 / (γ - 2)) := by
  rw [one_div, Real.log_inv]; linarith [Real.log_neg h0 h1]

lemma Karg_tendsto (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) :
    Tendsto (fun n : ℕ => (1 - ξ) * Real.log (Real.log n) / Real.log (1 / (γ - 2)))
      atTop atTop :=
  (tendsto_loglog_nat.const_mul_atTop (by linarith : 0 < 1 - ξ)).atTop_div_const
    (log_inv_delta_pos h0 h1)

/-- `K(n) → ∞`: for every `M`, eventually `M ≤ K(n)`. -/
lemma K_ge (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, M ≤ Khor γ ξ n := by
  filter_upwards [(Karg_tendsto h0 h1 hξ1).eventually_ge_atTop (M : ℝ)] with n h
  exact Nat.le_floor h

/-- `K(n) ≤ (1-ξ) log log n / log(1/δ)`, eventually. -/
lemma K_le (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (Khor γ ξ n : ℝ) ≤ (1 - ξ) * Real.log (Real.log n) / Real.log (1 / (γ - 2)) := by
  filter_upwards [(Karg_tendsto h0 h1 hξ1).eventually_ge_atTop 0] with n h
  exact Nat.floor_le h

/-- `(1-ξ) log log n / log(1/δ) ≤ 2 K(n)`, eventually (so
`ε_n = 1/(2K(n)) = O(1/log log n)`). -/
lemma K_two (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ξ) * Real.log (Real.log n) / Real.log (1 / (γ - 2)) ≤ 2 * (Khor γ ξ n : ℝ) := by
  filter_upwards [K_ge h0 h1 hξ1 1] with n hK
  have := Nat.lt_floor_add_one ((1 - ξ) * Real.log (Real.log n) / Real.log (1 / (γ - 2)))
  have hK' : (1 : ℝ) ≤ Khor γ ξ n := by exact_mod_cast hK
  unfold Khor at hK' ⊢
  linarith

/-- `K(n) ≤ C_K log n` with `C_K = (1-ξ)/log(1/δ)`, eventually. -/
lemma K_le_log (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (Khor γ ξ n : ℝ) ≤ (1 - ξ) / Real.log (1 / (γ - 2)) * Real.log n := by
  filter_upwards [K_le h0 h1 hξ1, tendsto_log_nat.eventually_ge_atTop 0] with n hK hL
  have hl := log_inv_delta_pos h0 h1
  have : Real.log (Real.log n) ≤ Real.log n := Real.log_le_self hL
  calc (Khor γ ξ n : ℝ) ≤ _ := hK
    _ ≤ (1 - ξ) * Real.log n / Real.log (1 / (γ - 2)) := by
        apply div_le_div_of_nonneg_right _ hl.le
        exact mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring

/-- `thm:main-shells-uniform`, display `eqn:deltaK-bound`, eventually in `n`:
`δ^(K(n)+1) ≥ δ (log n)^(-(1-ξ))`. -/
lemma deltaK_bound (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (γ - 2) * Real.log n ^ (-(1 - ξ)) ≤ (γ - 2) ^ (Khor γ ξ n + 1) := by
  filter_upwards [K_le h0 h1 hξ1, tendsto_log_nat.eventually_gt_atTop 1] with n hK hL
  exact horizon_pow_ge h0 h1 hL hK

/-- `(log n)^p exp(-c (log n)^ξ) → 0` for `c, ξ > 0` and any `p`:
"vanishes faster than any power of `1/log n`". -/
lemma tendsto_logpow_mul_exp {c p : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => Real.log n ^ p * exp (-(c * Real.log n ^ ξ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / ξ) c hc).comp (tendsto_logpow hξ)
  refine h.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 0] with n hn
  simp only [Function.comp_apply, neg_mul]
  rw [← Real.rpow_mul hn, mul_div_cancel₀ _ hξ.ne']

/-- `exp(-c (log n)^ξ) → 0` for `c, ξ > 0`. -/
lemma tendsto_exp_logpow {c : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => exp (-(c * Real.log n ^ ξ))) atTop (𝓝 0) := by
  have := tendsto_logpow_mul_exp (p := 0) hc hξ
  refine this.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
  rw [Real.rpow_zero, one_mul]

variable {G a b : ℝ} {lam S : ℕ → ℝ}

/-- `thm:main-shells-uniform`, (U1): "by `eqn:deltaK-bound` and
`log S = log n + O(1)`": eventually
`δ^(K(n)+1) log S ≥ (3δ/4) (log n)^ξ`. -/
lemma Dlog (St : Standing γ G a b lam S) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      3 * (γ - 2) / 4 * Real.log n ^ ξ ≤ (γ - 2) ^ (Khor γ ξ n + 1) * Real.log (S n) := by
  filter_upwards [deltaK_bound St.d0 St.d1 hξ1, St.ev,
    tendsto_log_nat.eventually_ge_atTop (max 2 (-4 * Real.log a))] with n hK hn hL
  set L := Real.log n with hLdef
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hLa : -4 * Real.log a ≤ L := le_trans (le_max_right _ _) hL
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hlogS : 3 / 4 * L ≤ Real.log (S n) := by
    have h1 : Real.log (a * n) ≤ Real.log (S n) :=
      Real.log_le_log (mul_pos St.ha hn0) hn.2.2.1
    rw [Real.log_mul St.ha.ne' hn0.ne'] at h1
    linarith
  have hL0 : 0 < L := by linarith
  have hpow : L ^ (-(1 - ξ)) * L = L ^ ξ := by
    have : L ^ ξ = L ^ (-(1 - ξ)) * L ^ (1 : ℝ) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    rw [this, Real.rpow_one]
  have hnn : 0 ≤ (γ - 2) * L ^ (-(1 - ξ)) := by
    have := St.d0; have := Real.rpow_nonneg hL0.le (-(1 - ξ)); positivity
  calc 3 * (γ - 2) / 4 * L ^ ξ = (γ - 2) * L ^ (-(1 - ξ)) * (3 / 4 * L) := by
        rw [← hpow]; ring
    _ ≤ (γ - 2) ^ (Khor γ ξ n + 1) * Real.log (S n) :=
        mul_le_mul hK hlogS (by linarith) (pow_pos St.d0 _).le

/-- Consequence of `Dlog`: for `t > 0`, eventually
`S^(-t δ^(K(n)+1)) ≤ exp(-(3tδ/4) (log n)^ξ)`. -/
lemma S_pow_deltaK (St : Standing γ G a b lam S) (hξ1 : ξ < 1) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop,
      S n ^ (-(t * (γ - 2) ^ (Khor γ ξ n + 1)))
        ≤ exp (-(3 * t * (γ - 2) / 4 * Real.log n ^ ξ)) := by
  filter_upwards [Dlog St hξ1, St.ev] with n hD hn
  rw [Real.rpow_def_of_pos (by linarith [hn.2.1])]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hD ht.le
  nlinarith

/-- The spacing `ρ_n = (c₂/c₁) S^(-(1-δ)δ^(K(n)+1)/2)` of point (U1). -/
noncomputable def rho (c1 c2 γ ξ : ℝ) (S : ℕ → ℝ) (n : ℕ) : ℝ :=
  c2 / c1 * S n ^ (-((1 - (γ - 2)) / 2 * (γ - 2) ^ (Khor γ ξ n + 1)))

/-- `thm:main-shells-uniform`, point (U1): with `c₁, c₂` of
`eqn:wbar-uniform`, for `n` large, `0 ≤ ρ_n ≤ 1/2`,
`ρ_n ≤ (c₂/c₁) exp(-(3(1-δ)δ/8) (log n)^ξ)` (display `eqn:rho-bound`)
and `w̄_j ≤ ρ_n w̄_{j+1}` for every `j ≤ K(n)`. -/
theorem rho_props (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {c1 c2 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k,
      c1 * S n ^ ex γ k ≤ wb lam S G γ n k ∧ wb lam S G γ n k ≤ c2 * S n ^ ex γ k) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ rho c1 c2 γ ξ S n ∧ rho c1 c2 γ ξ S n ≤ 1 / 2 ∧
      rho c1 c2 γ ξ S n
        ≤ c2 / c1 * exp (-(3 * ((1 - (γ - 2)) / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) ∧
      ∀ j ≤ Khor γ ξ n, wb lam S G γ n j ≤ rho c1 c2 γ ξ S n * wb lam S G γ n (j + 1) := by
  have ht : 0 < (1 - (γ - 2)) / 2 := by linarith [St.d1]
  have hc : 0 < 3 * ((1 - (γ - 2)) / 2) * (γ - 2) / 4 := by have := St.d0; positivity
  have hlim := (tendsto_exp_logpow hc hξ0).const_mul (c2 / c1)
  rw [mul_zero] at hlim
  filter_upwards [S_pow_deltaK St hξ1 ht, hb, St.ev, wbar_pos_ev St,
    hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))] with n hSp hb hn hp hhalf
  have hS0 : 0 < S n := by linarith [hn.2.1]
  have hup : rho c1 c2 γ ξ S n
      ≤ c2 / c1 * exp (-(3 * ((1 - (γ - 2)) / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) :=
    mul_le_mul_of_nonneg_left hSp (by positivity)
  have hnn : 0 ≤ rho c1 c2 γ ξ S n := by
    unfold rho; have := Real.rpow_pos_of_pos hS0
      (-((1 - (γ - 2)) / 2 * (γ - 2) ^ (Khor γ ξ n + 1))); positivity
  refine ⟨hnn, hup.trans hhalf, hup, fun j hj => ?_⟩
  obtain ⟨hr1, hr2⟩ := wbar_ratio_ge (fun j => wb lam S G γ n j) hc1 hc2 hn.2.1 St.d0 St.d1
    hb hj
  set x := (1 - (γ - 2)) * (γ - 2) ^ (Khor γ ξ n + 1) / 2 with hx
  have hq : 0 < c1 / c2 * S n ^ x := by have := Real.rpow_pos_of_pos hS0 x; positivity
  have hrho : rho c1 c2 γ ξ S n = 1 / (c1 / c2 * S n ^ x) := by
    unfold rho
    rw [show -((1 - (γ - 2)) / 2 * (γ - 2) ^ (Khor γ ξ n + 1)) = -x by rw [hx]; ring,
      Real.rpow_neg hS0.le]
    field_simp
  have h3 : c1 / c2 * S n ^ x ≤ wb lam S G γ n (j + 1) / wb lam S G γ n j := hr2.trans hr1
  rw [le_div_iff₀ (hp j)] at h3
  rw [hrho, div_mul_eq_mul_div, one_mul, le_div_iff₀ hq]
  linarith

/-- `thm:main-shells-uniform`, (U1), display `eqn:rho-bound`: "`ρ_n`
vanishes faster than any power of `1/log n`": `(log n)^p ρ_n → 0` for
every real `p`. -/
theorem rho_fast (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {c1 c2 : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ k,
      c1 * S n ^ ex γ k ≤ wb lam S G γ n k ∧ wb lam S G γ n k ≤ c2 * S n ^ ex γ k) (p : ℝ) :
    Tendsto (fun n : ℕ => Real.log n ^ p * rho c1 c2 γ ξ S n) atTop (𝓝 0) := by
  have hc : 0 < 3 * ((1 - (γ - 2)) / 2) * (γ - 2) / 4 := by
    have := St.d0; have : 0 < (1 - (γ - 2)) / 2 := by linarith [St.d1]
    positivity
  have hlim := (tendsto_logpow_mul_exp (p := p) hc hξ0).const_mul (c2 / c1)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [rho_props St hξ0 hξ1 hc1 hc2 hb, tendsto_log_nat.eventually_ge_atTop 0]
      with n h hL
    exact mul_nonneg (Real.rpow_nonneg hL _) h.1
  · filter_upwards [rho_props St hξ0 hξ1 hc1 hc2 hb, tendsto_log_nat.eventually_ge_atTop 0]
      with n h hL
    have := mul_le_mul_of_nonneg_left h.2.2.1 (Real.rpow_nonneg hL p)
    linarith

end horizon

/-! ### Corollary `cor:ball-small` -/

section ballsmall

variable {γ ξ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `cor:ball-small`, deterministic core ("Outside the exceptional event
... by (U1), and in particular by `eqn:wbar-uniform`, ... using
`i_max ≤ w̄_0/√S = o(w̄_{K(n)-1})` ... gives the claim for `n` large"):
for `n` large, whenever `i_max ≤ w̄_0/√S` and `|V(k)| ≤ 2 w̄_{k-1}` for
`1 ≤ k ≤ K(n)`, `|B(K(n))| = i_max + Σ_{k=1}^{K(n)} |V(k)| ≤
n exp(-(δ/8)(log n)^ξ)`. -/
theorem ball_small (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (imax : ℝ) (V : ℕ → ℝ),
      imax ≤ wb lam S G γ n 0 / Real.sqrt (S n) →
      (∀ k < Khor γ ξ n, V (k + 1) ≤ 2 * wb lam S G γ n k) →
      imax + ∑ k ∈ range (Khor γ ξ n), V (k + 1)
        ≤ n * exp (-((γ - 2) / 8 * Real.log n ^ ξ)) := by
  obtain ⟨c1, c2, hc1, hc2, hb⟩ := wbar_bounds_S St
  have hδ := St.d0
  have hev5 : ∀ᶠ n : ℕ in atTop, 5 * c2 * b ≤ exp ((γ - 2) / 4 * Real.log n ^ ξ) := by
    have := ((tendsto_logpow hξ0).const_mul_atTop (by positivity : 0 < (γ - 2) / 4))
    filter_upwards [(tendsto_exp_atTop.comp this).eventually_ge_atTop (5 * c2 * b)] with n h
    exact h
  filter_upwards [rho_props St hξ0 hξ1 hc1 hc2 hb, S_pow_deltaK St hξ1 (one_half_pos),
    K_ge St.d0 St.d1 hξ1 1, St.ev, wbar_pos_ev St, hb, hev5] with n hr hSp hK1 hn hp hb hev5
  intro imax V himax hV
  obtain ⟨m, hm⟩ : ∃ m, Khor γ ξ n = m + 1 := Nat.exists_eq_add_one.mpr hK1
  rw [hm] at hV hSp ⊢
  have hrat : ∀ j < m, wb lam S G γ n j ≤ rho c1 c2 γ ξ S n * wb lam S G γ n (j + 1) :=
    fun j hj => hr.2.2.2 j (by omega)
  have hchain := ball_small_chain V (fun j => wb lam S G γ n j) (imax := imax) hr.1 hr.2.1
    (fun j => (hp j).le) hrat rfl hV
  -- `i_max ≤ w̄_0/√S ≤ w̄_0 ≤ w̄_m`
  have hmono := mono_of_ratio (fun j => wb lam S G γ n j) (by linarith [hr.2.1])
    (fun j => (hp j).le) (N := m + 1) (fun j hj => hr.2.2.2 j (by omega)) m (by omega) 0
    (Nat.zero_le m)
  have hsq : 1 ≤ Real.sqrt (S n) := Real.one_le_sqrt.mpr hn.2.1
  have himax' : imax ≤ wb lam S G γ n m :=
    himax.trans ((div_le_self (hp 0).le hsq).trans hmono)
  have hbd := (ball_small_bound (wK := wb lam S G γ n m) (imax := imax) (m := m) hn.2.1
    St.d0.le St.d1.le hc2.le (hb m).2).2 himax'
  have hexp : S n ^ (-((γ - 2) ^ (m + 2) / 2)) ≤ exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) := by
    rw [show -((γ - 2) ^ (m + 2) / 2) = -(1 / 2 * (γ - 2) ^ (m + 1 + 1)) by ring]
    exact hSp
  have hS0 : 0 < S n := by linarith [hn.2.1]
  have hn0 : (0:ℝ) ≤ n := by linarith [hn.1]
  have hE : 5 * c2 * b * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ))
      ≤ exp (-((γ - 2) / 8 * Real.log n ^ ξ)) := by
    calc 5 * c2 * b * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ))
        ≤ exp ((γ - 2) / 4 * Real.log n ^ ξ) * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) :=
          mul_le_mul_of_nonneg_right hev5 (exp_pos _).le
      _ = exp (-((γ - 2) / 8 * Real.log n ^ ξ)) := by rw [← Real.exp_add]; congr 1; ring
  calc imax + ∑ k ∈ range (m + 1), V (k + 1) ≤ imax + 4 * wb lam S G γ n m :=
        hchain.1.trans hchain.2
    _ ≤ 5 * c2 * S n * S n ^ (-((γ - 2) ^ (m + 2) / 2)) := hbd
    _ ≤ 5 * c2 * (b * n) * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) := by
        apply mul_le_mul _ hexp (Real.rpow_nonneg hS0.le _) (by have := St.hb; positivity)
        exact mul_le_mul_of_nonneg_left hn.2.2.2.1 (by positivity)
    _ = n * (5 * c2 * b * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ))) := by ring
    _ ≤ n * exp (-((γ - 2) / 8 * Real.log n ^ ξ)) := mul_le_mul_of_nonneg_left hE hn0

/-- `cor:ball-small`: `n exp(-(δ/8)(log n)^ξ) = o(n)`. -/
theorem ball_small_littleO (hδ : 0 < γ - 2) (hξ0 : 0 < ξ) :
    (fun n : ℕ => (n : ℝ) * exp (-((γ - 2) / 8 * Real.log n ^ ξ))) =o[atTop]
      fun n : ℕ => (n : ℝ) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [(tendsto_exp_logpow (by positivity : 0 < (γ - 2) / 8) hξ0).eventually
    (ge_mem_nhds hc)] with n h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- `cor:ball-small`, probabilistic form: if, outside an exceptional event
`E_n` with `P[E_n] ≤ exp(-n^β)` (Theorem `thm:main-shells-uniform`), the
shell sizes satisfy `|V(k)| ≤ 2 w̄_{k-1}` for `1 ≤ k ≤ K(n)`, and
`i_max ≤ w̄_0/√S`, then with probability at least `1 - exp(-n^β)`
(for `n` large) `|B(K(n))| ≤ n exp(-(δ/8)(log n)^ξ)`. -/
theorem ball_small_prob (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (imax : ℕ → ℝ) (V : ∀ n, Ω n → ℕ → ℝ) (E : ∀ n, Set (Ω n)) {β : ℝ}
    (himax : ∀ᶠ n in atTop, imax n ≤ wb lam S G γ n 0 / Real.sqrt (S n))
    (hgood : ∀ᶠ n in atTop, ∀ ω ∉ E n, ∀ k < Khor γ ξ n, V n ω (k + 1) ≤ 2 * wb lam S G γ n k)
    (hE : ∀ᶠ n in atTop, (μ n).real (E n) ≤ exp (-((n : ℝ) ^ β))) :
    ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | (n : ℝ) * exp (-((γ - 2) / 8 * Real.log n ^ ξ))
        < imax n + ∑ k ∈ range (Khor γ ξ n), V n ω (k + 1)} ≤ exp (-((n : ℝ) ^ β)) := by
  filter_upwards [ball_small St hξ0 hξ1, himax, hgood, hE] with n hb hi hg hE
  refine le_trans (measureReal_mono ?_) hE
  intro ω hω
  by_contra hωE
  exact absurd (hb (imax n) (V n ω) hi (hg ω hωE)) (not_le.mpr hω)

end ballsmall

/-! ### Points (U2) and (U3) of the proof of `thm:main-shells-uniform` -/

section U23

variable {γ ξ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `log n ≤ ε n^r`, eventually, for `ε, r > 0`. -/
lemma log_le_eps_rpow {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ ε * (n : ℝ) ^ r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hr).bound hε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (0 : ℝ)] with n h hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn r)] at h
  exact (le_abs_self _).trans h

/-- A stretched exponential in `log n` is eventually below any positive
power of `n`: for `α, C > 0` and `ξ < 1`, eventually
`exp(c (log n)^ξ) ≤ C n^α`. ("the two polynomial bounds being eventually
smaller than this", (U2).) -/
lemma exp_logpow_le_rpow (hξ1 : ξ < 1) {α C c : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, exp (c * Real.log n ^ ξ) ≤ C * (n : ℝ) ^ α := by
  have h1 := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ξ)).comp tendsto_log_nat).eventually
    (ge_mem_nhds (by positivity : (0:ℝ) < α / (2 * (|c| + 1))))
  filter_upwards [h1, tendsto_log_nat.eventually_ge_atTop (max 1 (2 * |Real.log C| / α)),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n h1 hL hn
  simp only [Function.comp_apply] at h1
  set L := Real.log n with hLdef
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 2 * |Real.log C| / α ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ ξ = L ^ (-(1 - ξ)) * L := by
    have : L ^ ξ = L ^ (-(1 - ξ)) * L ^ (1 : ℝ) := by
      rw [← Real.rpow_add hL0]; congr 1; ring
    rw [this, Real.rpow_one]
  have hLξ : 0 ≤ L ^ ξ := Real.rpow_nonneg hL0.le _
  have hc1 : c * L ^ ξ ≤ α / 2 * L := by
    have hp : 0 ≤ L ^ (-(1 - ξ)) := Real.rpow_nonneg hL0.le _
    have : (|c| + 1) * L ^ (-(1 - ξ)) ≤ α / 2 := by
      have h' := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ |c| + 1)
      have : (|c| + 1) * (α / (2 * (|c| + 1))) = α / 2 := by field_simp
      linarith
    calc c * L ^ ξ ≤ (|c| + 1) * L ^ ξ :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hLξ
      _ = (|c| + 1) * L ^ (-(1 - ξ)) * L := by rw [hsplit]; ring
      _ ≤ α / 2 * L := mul_le_mul_of_nonneg_right this hL0.le
  have hc2 : -Real.log C ≤ α / 2 * L := by
    rw [div_le_iff₀ hα] at hL2; linarith [neg_abs_le (Real.log C)]
  rw [Real.rpow_def_of_pos hn, ← Real.exp_log hC, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by rw [← hLdef]; linarith)

/-- The accuracy `ε̂_n = 1/(8K(n)²)` of the proof of
`thm:main-shells-uniform`: eventually `ε̂_n ≥ 1/(8 C_K² (log n)²)`. -/
lemma epsh_ge (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      1 / (8 * ((1 - ξ) / Real.log (1 / (γ - 2))) ^ 2 * Real.log n ^ 2)
        ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) := by
  filter_upwards [K_ge h0 h1 hξ1 1, K_le_log h0 h1 hξ1] with n hK1 hK
  have hK1' : (1 : ℝ) ≤ Khor γ ξ n := by exact_mod_cast hK1
  apply one_div_le_one_div_of_le (by positivity)
  have : (Khor γ ξ n : ℝ) ^ 2 ≤ ((1 - ξ) / Real.log (1 / (γ - 2)) * Real.log n) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hK 2
  nlinarith

/-- A sequence `f_n` with `(log n)² f_n → 0` is eventually at most
`ε̂_n = 1/(8K(n)²)` ("vanishes faster than any power of `1/log n`, while
`ε̂_n = Θ(1/(log log n)²)` does not"). -/
lemma le_epsh_of_tendsto (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1) {f : ℕ → ℝ}
    (hf : Tendsto (fun n : ℕ => Real.log n ^ (2 : ℝ) * f n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) := by
  set CK := (1 - ξ) / Real.log (1 / (γ - 2)) with hCK
  have hCK0 : 0 < CK := div_pos (by linarith) (log_inv_delta_pos h0 h1)
  filter_upwards [hf.eventually (ge_mem_nhds (by positivity : (0:ℝ) < 1 / (8 * CK ^ 2))),
    epsh_ge h0 h1 hξ1, tendsto_log_nat.eventually_gt_atTop 0] with n hf he hL
  rw [Real.rpow_two] at hf
  refine le_trans ?_ he
  have hL2 : 0 < Real.log n ^ 2 := by positivity
  calc f n = (Real.log n ^ 2 * f n) / Real.log n ^ 2 := by field_simp
    _ ≤ (1 / (8 * CK ^ 2)) / Real.log n ^ 2 := div_le_div_of_nonneg_right hf hL2.le
    _ = 1 / (8 * CK ^ 2 * Real.log n ^ 2) := by rw [div_div]

/-- `1/√S ≤ a^(-1/2) exp(-(log n)^ξ/2)`, eventually. -/
lemma inv_sqrt_S_le (St : Standing γ G a b lam S) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop,
      1 / Real.sqrt (S n) ≤ 1 / Real.sqrt a * exp (-(1 / 2 * Real.log n ^ ξ)) := by
  filter_upwards [St.ev, tendsto_log_nat.eventually_ge_atTop 1] with n hn hL
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr St.ha
  have hLξ : Real.log n ^ ξ ≤ Real.log n := by
    calc Real.log n ^ ξ ≤ Real.log n ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL hξ1.le
      _ = Real.log n := Real.rpow_one _
  have hD : Real.sqrt a * exp (1 / 2 * Real.log n ^ ξ) ≤ Real.sqrt (S n) := by
    calc Real.sqrt a * exp (1 / 2 * Real.log n ^ ξ) ≤ Real.sqrt a * exp (Real.log n * (1 / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hsa.le
      _ = Real.sqrt (a * n) := by
          rw [Real.sqrt_mul St.ha.le, Real.sqrt_eq_rpow (n : ℝ), Real.rpow_def_of_pos hn0]
      _ ≤ Real.sqrt (S n) := Real.sqrt_le_sqrt hn.2.2.1
  have hDpos : 0 < Real.sqrt a * exp (1 / 2 * Real.log n ^ ξ) := by positivity
  calc 1 / Real.sqrt (S n) ≤ 1 / (Real.sqrt a * exp (1 / 2 * Real.log n ^ ξ)) :=
        one_div_le_one_div_of_le hDpos hD
    _ = 1 / Real.sqrt a * exp (-(1 / 2 * Real.log n ^ ξ)) := by
        rw [Real.exp_neg]; field_simp

/-- `thm:main-shells-uniform`, point (U2): with
`θ_n = exp(-(δ/4)(log n)^ξ)`, for `n` large, uniformly in `k < K(n)` and
for every `W` with `w̄_k/2 ≤ W ≤ 2 w̄_k` (the frontier weight on `Ω_k`):
`W/S ≤ θ_n`, `w_max W/S ≥ 1/θ_n` and `w_max ≤ θ_n W` (so that
`max_{x∈V(k)} w_x ≤ θ_n W_k`), i.e. the three conditions
`eqn:theta-conditions` hold ("the two polynomial bounds being eventually
smaller than this"). -/
theorem U2_theta (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop, exp (-((γ - 2) / 4 * Real.log n ^ ξ)) ≤ 1 ∧
      ∀ k < Khor γ ξ n, ∀ W : ℝ, wb lam S G γ n k / 2 ≤ W → W ≤ 2 * wb lam S G γ n k →
        W / S n ≤ exp (-((γ - 2) / 4 * Real.log n ^ ξ)) ∧
        1 / exp (-((γ - 2) / 4 * Real.log n ^ ξ)) ≤ wmax γ n * W / S n ∧
        wmax γ n ≤ exp (-((γ - 2) / 4 * Real.log n ^ ξ)) * W := by
  obtain ⟨c1, c2, hc1, hc2, hb⟩ := wbar_bounds_S St
  obtain ⟨C1, C2, hC1, hC2, hbn⟩ := wbar_bounds_n St
  have hδ := St.d0
  obtain ⟨hα2, hα3⟩ := U2_exponents St.h2 St.h3
  have hev1 : ∀ᶠ n : ℕ in atTop, 2 * c2 ≤ exp ((γ - 2) / 8 * Real.log n ^ ξ) := by
    have := ((tendsto_logpow hξ0).const_mul_atTop (by positivity : 0 < (γ - 2) / 8))
    exact (tendsto_exp_atTop.comp this).eventually_ge_atTop (2 * c2)
  filter_upwards [hb, hbn, St.ev, wbar_pos_ev St, S_pow_deltaK St hξ1 one_half_pos, hev1,
    exp_logpow_le_rpow (c := (γ - 2) / 4) (C := C1 / (2 * b)) hξ1 hα2
      (div_pos hC1 (by linarith [St.hb])),
    exp_logpow_le_rpow (c := (γ - 2) / 4) hξ1 hα3 (by positivity : 0 < C1 / 2),
    tendsto_log_nat.eventually_ge_atTop 0] with n hb hbn hn hp hSp hev1 hP2 hP3 hL
  have hθpos : 0 < exp (-((γ - 2) / 4 * Real.log n ^ ξ)) := exp_pos _
  have hLξ : 0 ≤ Real.log n ^ ξ := Real.rpow_nonneg hL _
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hS0 : 0 < S n := by linarith [hn.2.1]
  have hθinv : 1 / exp (-((γ - 2) / 4 * Real.log n ^ ξ)) = exp ((γ - 2) / 4 * Real.log n ^ ξ) := by
    rw [Real.exp_neg, one_div, inv_inv]
  refine ⟨Real.exp_le_one_iff.mpr (by nlinarith), fun k hk W hW1 hW2 => ⟨?_, ?_, ?_⟩⟩
  · -- `W/S ≤ 2 w̄_k/S ≤ 2c₂ S^(-δ^(k+1)/2) ≤ 2c₂ S^(-δ^(K+1)/2) ≤ θ_n`
    have h1 : wb lam S G γ n k ≤ c2 * S n * S n ^ (-(1 / 2 * (γ - 2) ^ (Khor γ ξ n + 1))) := by
      refine (hb k).2.trans ?_
      rw [mul_assoc, ← Real.rpow_one_add' hS0.le (by
        have := pow_pos hδ (Khor γ ξ n + 1); have := pow_le_one₀ hδ.le St.d1.le (n := Khor γ ξ n + 1)
        linarith)]
      apply mul_le_mul_of_nonneg_left _ hc2.le
      apply Real.rpow_le_rpow_of_exponent_le hn.2.1
      have : (γ - 2) ^ (Khor γ ξ n + 1) ≤ (γ - 2) ^ (k + 1) :=
        pow_le_pow_of_le_one hδ.le St.d1.le (by omega)
      simp only [ex]; linarith
    rw [div_le_iff₀ hS0]
    have h2 : c2 * S n ^ (-(1 / 2 * (γ - 2) ^ (Khor γ ξ n + 1)))
        ≤ c2 * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) :=
      mul_le_mul_of_nonneg_left hSp hc2.le
    have h3 : 2 * c2 * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ))
        ≤ exp (-((γ - 2) / 4 * Real.log n ^ ξ)) := by
      calc 2 * c2 * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ))
          ≤ exp ((γ - 2) / 8 * Real.log n ^ ξ) *
              exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) :=
            mul_le_mul_of_nonneg_right hev1 (exp_pos _).le
        _ = exp (-((γ - 2) / 4 * Real.log n ^ ξ)) := by
            rw [← Real.exp_add]; congr 1; ring
    nlinarith
  · -- `w_max W / S ≥ (C₁/(2b)) n^(1/(γ-1) - δ/2) ≥ 1/θ_n`
    rw [hθinv]
    refine hP2.trans ?_
    rw [le_div_iff₀ hS0]
    have hWlo : C1 / 2 * (n : ℝ) ^ ex γ 0 ≤ W := by
      have := (hbn 0).1
      have hm : (n : ℝ) ^ ex γ 0 ≤ (n : ℝ) ^ ex γ k :=
        Real.rpow_le_rpow_of_exponent_le hn.1 (ex_mono hδ St.d1 (Nat.zero_le k))
      have := (hbn k).1
      nlinarith
    have hex : (n : ℝ) ^ (1 / (γ - 1) - (γ - 2) / 2) * n = wmax γ n * (n : ℝ) ^ ex γ 0 := by
      simp only [wmax]
      rw [← Real.rpow_add_one hn0.ne', ← Real.rpow_add hn0]; congr 1; simp only [ex]; ring
    have hw : 0 ≤ wmax γ n := Real.rpow_nonneg hn0.le _
    have hp2 : 0 ≤ C1 / (2 * b) * (n : ℝ) ^ (1 / (γ - 1) - (γ - 2) / 2) := by
      have := Real.rpow_nonneg hn0.le (1 / (γ - 1) - (γ - 2) / 2); have := St.hb; positivity
    calc C1 / (2 * b) * (n : ℝ) ^ (1 / (γ - 1) - (γ - 2) / 2) * S n
        ≤ C1 / (2 * b) * (n : ℝ) ^ (1 / (γ - 1) - (γ - 2) / 2) * (b * n) :=
          mul_le_mul_of_nonneg_left hn.2.2.2.1 hp2
      _ = wmax γ n * (C1 / 2 * (n : ℝ) ^ ex γ 0) := by
          rw [show C1 / (2 * b) * (n : ℝ) ^ (1 / (γ - 1) - (γ - 2) / 2) * (b * n)
              = C1 / 2 * ((n : ℝ) ^ (1 / (γ - 1) - (γ - 2) / 2) * n) * (b / b) by ring,
            div_self St.hb.ne', mul_one, hex]; ring
      _ ≤ wmax γ n * W := mul_le_mul_of_nonneg_left hWlo hw
  · -- `w_max ≤ θ_n (C₁/2) n^(1-δ/2) ≤ θ_n W`
    have hWlo : C1 / 2 * (n : ℝ) ^ ex γ 0 ≤ W := by
      have hm : (n : ℝ) ^ ex γ 0 ≤ (n : ℝ) ^ ex γ k :=
        Real.rpow_le_rpow_of_exponent_le hn.1 (ex_mono hδ St.d1 (Nat.zero_le k))
      have := (hbn k).1
      nlinarith
    have hex : (n : ℝ) ^ (1 - (γ - 2) / 2 - 1 / (γ - 1)) * wmax γ n = (n : ℝ) ^ ex γ 0 := by
      simp only [wmax]; rw [← Real.rpow_add hn0]; congr 1; simp only [ex]; ring
    have hw : 0 ≤ wmax γ n := Real.rpow_nonneg hn0.le _
    have hP3' : exp ((γ - 2) / 4 * Real.log n ^ ξ) * wmax γ n ≤ C1 / 2 * (n : ℝ) ^ ex γ 0 := by
      rw [← hex, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hP3 hw
    have : exp (-((γ - 2) / 4 * Real.log n ^ ξ)) * exp ((γ - 2) / 4 * Real.log n ^ ξ) = 1 := by
      rw [← Real.exp_add]; simp
    calc wmax γ n = exp (-((γ - 2) / 4 * Real.log n ^ ξ)) *
          (exp ((γ - 2) / 4 * Real.log n ^ ξ) * wmax γ n) := by rw [← mul_assoc, this, one_mul]
      _ ≤ exp (-((γ - 2) / 4 * Real.log n ^ ξ)) * (C1 / 2 * (n : ℝ) ^ ex γ 0) :=
          mul_le_mul_of_nonneg_left hP3' hθpos.le
      _ ≤ exp (-((γ - 2) / 4 * Real.log n ^ ξ)) * W := mul_le_mul_of_nonneg_left hWlo hθpos.le

/-- `thm:main-shells-uniform`, point (U2): "`C θ_n^a + C n^(-b)` vanishes
faster than any power of `1/log n`, while `ε̂_n = Θ(1/(log log n)²)` does
not. Therefore `eqn:good-event-bound2` holds, with the accuracy `ε̂_n`,
for all `n` large and all `k < K(n)` at once": for any `C ≥ 0`,
`a', b' > 0`, eventually `C θ_n^a' + C n^(-b') ≤ ε̂_n = 1/(8K(n)²)`. -/
theorem U2_rate (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {C a' b' : ℝ}
    (hC : 0 ≤ C) (ha' : 0 < a') (hb' : 0 < b') :
    ∀ᶠ n : ℕ in atTop,
      C * exp (-((γ - 2) / 4 * Real.log n ^ ξ)) ^ a' + C * (n : ℝ) ^ (-b')
        ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) := by
  apply le_epsh_of_tendsto h0 h1 hξ1
  have hl1 := (tendsto_logpow_mul_exp (p := 2) (by positivity : 0 < a' * ((γ - 2) / 4)) hξ0).const_mul C
  have hl2 := (tendsto_logpow_mul_exp (p := 2) hb' hξ0).const_mul C
  have hlim := hl1.add hl2
  rw [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [tendsto_log_nat.eventually_ge_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hL hn
    have := Real.rpow_nonneg hL (2 : ℝ)
    have := Real.rpow_nonneg hn.le (-b')
    have := Real.rpow_nonneg (exp_pos (-((γ - 2) / 4 * Real.log n ^ ξ))).le a'
    positivity
  · filter_upwards [tendsto_log_nat.eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n hL hn
    have hL2 := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ Real.log n) (2 : ℝ)
    have he1 : exp (-((γ - 2) / 4 * Real.log n ^ ξ)) ^ a'
        = exp (-(a' * ((γ - 2) / 4) * Real.log n ^ ξ)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have he2 : (n : ℝ) ^ (-b') ≤ exp (-(b' * Real.log n ^ ξ)) := by
      rw [Real.rpow_def_of_pos hn]
      apply Real.exp_le_exp.mpr
      have : Real.log n ^ ξ ≤ Real.log n := by
        calc Real.log n ^ ξ ≤ Real.log n ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL hξ1.le
          _ = Real.log n := Real.rpow_one _
      nlinarith
    rw [he1]
    have := mul_le_mul_of_nonneg_left he2 (mul_nonneg hL2 hC)
    nlinarith

/-- `thm:main-shells-uniform`, point (U3): "Since `ρ_n²` and `S^(-1/2)`
are both `o(ε̂_n)`, the bounds `R_k ≤ ε̂_n w̄_{k+1}` and
`R'_k ≤ ε̂_n w̄_k` hold for `n` large, uniformly in `k < K(n)`": for `n`
large, for every `1 ≤ k < K(n)`, (i) if `W_j ≤ 2 w̄_j` for `j < k` then
`Σ_{j<k} W_j ≤ ε̂_n w̄_{k+1}`, and (ii) if `i_max ≤ w̄_0/√S` then
`i_max + 2 Σ_{0<j<k} w̄_{j-1} ≤ ε̂_n w̄_k`. -/
theorem U3_corrections (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k < Khor γ ξ n →
      (∀ W : ℕ → ℝ, (∀ j < k, W j ≤ 2 * wb lam S G γ n j) →
        ∑ j ∈ range k, W j ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) * wb lam S G γ n (k + 1)) ∧
      (∀ imax : ℝ, imax ≤ wb lam S G γ n 0 / Real.sqrt (S n) →
        imax + 2 * ∑ j ∈ Ico 1 k, wb lam S G γ n (j - 1)
          ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) * wb lam S G γ n k) := by
  obtain ⟨c1, c2, hc1, hc2, hb⟩ := wbar_bounds_S St
  have hδ := St.d0
  set cρ := 3 * ((1 - (γ - 2)) / 2) * (γ - 2) / 4 with hcρ
  have hcρ0 : 0 < cρ := by have : 0 < (1 - (γ - 2)) / 2 := by linarith [St.d1]
                           positivity
  -- `1/√S + 4ρ_n² ≤ ε̂_n` eventually
  have hsmall : ∀ᶠ n : ℕ in atTop,
      1 / Real.sqrt (S n) + 4 * rho c1 c2 γ ξ S n ^ 2 ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) := by
    have hf : Tendsto (fun n : ℕ => Real.log n ^ (2 : ℝ) *
        (1 / Real.sqrt a * exp (-(1 / 2 * Real.log n ^ ξ)) +
          4 * (c2 / c1) ^ 2 * exp (-((2 * cρ) * Real.log n ^ ξ)))) atTop (𝓝 0) := by
      have l1 := (tendsto_logpow_mul_exp (p := 2) one_half_pos hξ0).const_mul (1 / Real.sqrt a)
      have l2 := (tendsto_logpow_mul_exp (p := 2) (by positivity : 0 < 2 * cρ) hξ0).const_mul
        (4 * (c2 / c1) ^ 2)
      have := l1.add l2
      rw [mul_zero, mul_zero, add_zero] at this
      refine this.congr' (Eventually.of_forall fun n => ?_)
      ring
    filter_upwards [le_epsh_of_tendsto St.d0 St.d1 hξ1 hf, inv_sqrt_S_le St hξ1,
      rho_props St hξ0 hξ1 hc1 hc2 hb] with n he hs hr
    have hr2 : rho c1 c2 γ ξ S n ^ 2 ≤ (c2 / c1) ^ 2 * exp (-((2 * cρ) * Real.log n ^ ξ)) := by
      have := pow_le_pow_left₀ hr.1 hr.2.2.1 2
      rw [mul_pow, ← Real.exp_nat_mul] at this
      convert this using 3; ring
    linarith
  filter_upwards [hsmall, rho_props St hξ0 hξ1 hc1 hc2 hb, wbar_pos_ev St, St.ev] with
    n hsmall hr hp hn k hk1 hkK
  have hS0 : 0 < S n := by linarith [hn.2.1]
  have hsq : 0 ≤ 1 / Real.sqrt (S n) := by positivity
  have hrat : ∀ j < Khor γ ξ n + 1,
      wb lam S G γ n j ≤ rho c1 c2 γ ξ S n * wb lam S G γ n (j + 1) :=
    fun j hj => hr.2.2.2 j (by omega)
  refine ⟨fun W hW => ?_, fun imax himax => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨c1', c2', c3'⟩ := U3_R_chain W (fun j => wb lam S G γ n j) hr.1 hr.2.1
      (fun j => (hp j).le) hrat (N := Khor γ ξ n + 1) (m := m) (by omega) hW
    have : 4 * rho c1 c2 γ ξ S n ^ 2 * wb lam S G γ n (m + 2)
        ≤ 1 / (8 * (Khor γ ξ n : ℝ) ^ 2) * wb lam S G γ n (m + 1 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (hp _).le
    linarith
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      have := U3_Rprime_k1 hr.2.1 hS0 (hp 1).le (hrat 0 (by omega)) himax
      simp only [Ico_self, sum_empty, mul_zero, add_zero]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (hp 1).le)
      linarith [sq_nonneg (rho c1 c2 γ ξ S n)]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      obtain ⟨d1, d2⟩ := U3_Rprime_chain (fun j => wb lam S G γ n j) hr.1 hr.2.1 hS0
        (fun j => (hp j).le) hrat (N := Khor γ ξ n + 1) (m := m) (by omega) himax
      have := mul_le_mul_of_nonneg_right hsmall (hp (m + 2)).le
      linarith

end U23

/-! ### Point (U5) and the expectations of `thm:main-shells-uniform` -/

section U5

variable {γ ξ G a b : ℝ} {lam S : ℕ → ℝ}

/-- `4 n exp(-c n^β₀) ≤ exp(-n^β)` eventually, for `c, β₀ > 0`, `β < β₀`. -/
lemma nat_mul_exp_le {c β₀ β : ℝ} (hc : 0 < c) (hβ₀ : 0 < β₀) (hβ : β < β₀) :
    ∀ᶠ n : ℕ in atTop, 4 * n * exp (-(c * (n : ℝ) ^ β₀)) ≤ exp (-((n : ℝ) ^ β)) := by
  have h1 := (tendsto_nat_rpow_zero (by linarith : β₀ / 2 - β₀ < 0)).eventually
    (ge_mem_nhds (by linarith : (0:ℝ) < c / 2))
  have h2 := (tendsto_rpow_mul_exp_neg_rpow (s := 1) (by linarith : 0 < β₀ / 2)).eventually
    (ge_mem_nhds one_pos)
  filter_upwards [h1, h2, const_mul_exp_le (A := 4) (by norm_num) (by linarith : 0 < c / 2) hβ₀ hβ,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (0 : ℝ)] with n h1 h2 h3 hn
  rw [Real.rpow_one] at h2
  have hsplit : (n : ℝ) ^ (β₀ / 2) = (n : ℝ) ^ (β₀ / 2 - β₀) * (n : ℝ) ^ β₀ := by
    rw [← Real.rpow_add hn]; ring_nf
  have hpow : (n : ℝ) ^ (β₀ / 2) ≤ c / 2 * (n : ℝ) ^ β₀ := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn.le _)
  have he : (n : ℝ) * exp (-(c / 2 * (n : ℝ) ^ β₀)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hn.le) h2
  calc 4 * n * exp (-(c * (n : ℝ) ^ β₀))
      = 4 * ((n : ℝ) * exp (-(c / 2 * (n : ℝ) ^ β₀))) * exp (-(c / 2 * (n : ℝ) ^ β₀)) := by
        rw [show -(c * (n : ℝ) ^ β₀) = -(c / 2 * (n : ℝ) ^ β₀) + -(c / 2 * (n : ℝ) ^ β₀) by ring,
          Real.exp_add]; ring
    _ ≤ 4 * 1 * exp (-(c / 2 * (n : ℝ) ^ β₀)) := by gcongr
    _ ≤ exp (-((n : ℝ) ^ β)) := by rw [mul_one]; exact h3

/-- `thm:main-shells-uniform`, point (U5): "Summing it over `k < K(n)` and
using the monotonicity of `w̄_k` ... `≤ 4K(n) exp(-Θ(n^β₀/(log log n)⁴))
≤ exp(-n^β)` for every fixed `β < β₀` and `n` large", with
`ε̂_n = 1/(8K(n)²)` and `β₀ = 1 - δ²/2 - 1/(γ-1)`. -/
theorem U5_union (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {β : ℝ}
    (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ range (Khor γ ξ n),
        4 * exp (-((1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 * wb lam S G γ n (k + 1)
          / (6 * wmax γ n)))
        ≤ exp (-((n : ℝ) ^ β)) := by
  obtain ⟨C1, C2, hC1, hC2, h⟩ := beta_exponent_theta St
  set β₀ := 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1) with hβ₀
  have hβ₀0 : 0 < β₀ := (beta_exponent_ge St.h2 St.h3 0).2
  set β'' := (max β (β₀ / 2) + β₀) / 2 with hβ''
  have hm1 : max β (β₀ / 2) < β₀ := max_lt hβ (by linarith)
  have hβ''0 : 0 < β'' := by
    have := le_max_right β (β₀ / 2); rw [hβ'']; linarith
  have hββ : β < β'' := by have := le_max_left β (β₀ / 2); rw [hβ'']; linarith
  have hβ''1 : β'' < β₀ := by rw [hβ'']; linarith
  set r := (β₀ - β'') / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set CK := (1 - ξ) / Real.log (1 / (γ - 2)) with hCK
  have hCK0 : 0 < CK := div_pos (by linarith) (log_inv_delta_pos St.d0 St.d1)
  set c' := C1 / (384 * CK ^ 4) with hc'
  have hc'0 : 0 < c' := by positivity
  filter_upwards [h, epsh_ge St.d0 St.d1 hξ1, log_le_eps_rpow one_pos hr0,
    log_le_eps_rpow (inv_pos.mpr hCK0) one_pos, K_le_log St.d0 St.d1 hξ1,
    tendsto_log_nat.eventually_gt_atTop 0, St.ev, nat_mul_exp_le hc'0 hβ''0 hββ] with
    n h he hLr hLn hK hL hn hfin
  set L := Real.log n with hLdef
  have hn0 : (0:ℝ) < n := by linarith [hn.1]
  have hw : 0 < wmax γ n := Real.rpow_pos_of_pos hn0 _
  set e := 1 / (8 * CK ^ 2 * L ^ 2) with he_def
  have he0 : 0 ≤ e := by positivity
  have hL4 : L ^ 4 ≤ (n : ℝ) ^ (β₀ - β'') := by
    have := pow_le_pow_left₀ hL.le (by linarith : L ≤ (n : ℝ) ^ r) 4
    rw [← Real.rpow_natCast ((n : ℝ) ^ r), ← Real.rpow_mul hn0.le] at this
    convert this using 2; rw [hr]; push_cast; ring
  have hterm : ∀ k ∈ range (Khor γ ξ n),
      4 * exp (-((1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)))
        ≤ 4 * exp (-(c' * (n : ℝ) ^ β'')) := by
    intro k _
    have h1 : C1 * (n : ℝ) ^ β₀ ≤ wb lam S G γ n (k + 1) / wmax γ n :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn.1
        (beta_exponent_ge St.h2 St.h3 k).1) hC1.le).trans (h k).1
    have h2 : e ^ 2 ≤ (1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ he0 he 2
    have h3 : c' * (n : ℝ) ^ β'' ≤ e ^ 2 / 6 * (C1 * (n : ℝ) ^ β₀) := by
      have hsplit : (n : ℝ) ^ β₀ = (n : ℝ) ^ β'' * (n : ℝ) ^ (β₀ - β'') := by
        rw [← Real.rpow_add hn0]; ring_nf
      have hq : e ^ 2 / 6 * C1 = c' / L ^ 4 := by
        rw [he_def, hc']; field_simp; ring
      have hnb := Real.rpow_nonneg hn0.le β''
      have hL40 : 0 < L ^ 4 := by positivity
      calc c' * (n : ℝ) ^ β'' = c' / L ^ 4 * ((n : ℝ) ^ β'' * L ^ 4) := by field_simp
        _ ≤ c' / L ^ 4 * ((n : ℝ) ^ β'' * (n : ℝ) ^ (β₀ - β'')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL4 hnb) (by positivity)
        _ = c' / L ^ 4 * (n : ℝ) ^ β₀ := by rw [← hsplit]
        _ = e ^ 2 / 6 * (C1 * (n : ℝ) ^ β₀) := by rw [← hq]; ring
    have h4 : e ^ 2 / 6 * (C1 * (n : ℝ) ^ β₀)
        ≤ (1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 / 6 * (wb lam S G γ n (k + 1) / wmax γ n) := by
      apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h5 : (1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 * wb lam S G γ n (k + 1) / (6 * wmax γ n)
        = (1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 / 6 * (wb lam S G γ n (k + 1) / wmax γ n) := by
      field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hKn : (Khor γ ξ n : ℝ) ≤ n := by
    have : CK * L ≤ n := by
      have := mul_le_mul_of_nonneg_left hLn hCK0.le
      rw [← mul_assoc, mul_inv_cancel₀ hCK0.ne', one_mul, Real.rpow_one] at this
      exact this
    linarith
  calc _ ≤ ∑ k ∈ range (Khor γ ξ n), 4 * exp (-(c' * (n : ℝ) ^ β'')) := sum_le_sum hterm
    _ = Khor γ ξ n * (4 * exp (-(c' * (n : ℝ) ^ β''))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ n * (4 * exp (-(c' * (n : ℝ) ^ β''))) :=
        mul_le_mul_of_nonneg_right hKn (by positivity)
    _ = 4 * n * exp (-(c' * (n : ℝ) ^ β'')) := by ring
    _ ≤ _ := hfin

/-- `thm:main-shells-uniform`, the probability bound (first display),
from (U5): if `p_n(k) = P[Ω_k^c]` satisfies `p_n(0) = 0` and, by
(U1)-(U4), the one-step bound `eqn:good-event-bound` with accuracy
`ε̂_n = 1/(8K(n)²)` holds for all `k < K(n)` once `n` is large (a
hypothesis: the conditional Chernoff bound and the union bound), then
for every `β < 1 - δ²/2 - 1/(γ-1)`, `P[Ω_{K(n)}^c] ≤ exp(-n^β)` for `n`
large. -/
theorem U5_tail (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (p : ℕ → ℕ → ℝ) (hp0 : ∀ᶠ n in atTop, p n 0 = 0)
    (hstep : ∀ᶠ n in atTop, ∀ k < Khor γ ξ n, p n (k + 1) ≤ p n k +
      4 * exp (-((1 / (8 * (Khor γ ξ n : ℝ) ^ 2)) ^ 2 * wb lam S G γ n (k + 1)
        / (6 * wmax γ n))))
    {β : ℝ} (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop, p n (Khor γ ξ n) ≤ exp (-((n : ℝ) ^ β)) := by
  filter_upwards [hp0, hstep, U5_union St hξ0 hξ1 hβ] with n h0 hs hU
  exact (good_event_sum (p n) _ _ h0 hs).trans hU

/-- Generic form of the "Expectations" step of the proof of
`thm:main-shells-uniform`: if `0 ≤ X_k ≤ T_n` a.s. with `T_n ≤ B n`,
`C₁ √n ≤ A_{n,k} ≤ T_n` and `P[|X_k - A_{n,k}| > ε_n A_{n,k}] ≤ exp(-n^β)`
(`β > 0`, `ε_n = 1/(2K(n))`) for all `1 ≤ k ≤ K(n)` and `n` large, then
`E[X_k] = A_{n,k} (1 + O(1/log log n))` uniformly in `1 ≤ k ≤ K(n)`. -/
theorem expect_unif_generic (h0 : 0 < γ - 2) (h1 : γ - 2 < 1) (hξ1 : ξ < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, ℕ → Ω n → ℝ) (hX : ∀ n k, Measurable (X n k)) (T : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hT : ∀ᶠ n in atTop, T n ≤ B * n) (A : ℕ → ℕ → ℝ) {C1 : ℝ} (hC1 : 0 < C1)
    (hA : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      C1 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ A n k ∧ A n k ≤ T n)
    (hXT : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      ∀ᵐ ω ∂(μ n), 0 ≤ X n k ω ∧ X n k ω ≤ T n)
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      (μ n).real {ω | 1 / (2 * (Khor γ ξ n : ℝ)) * A n k < |X n k ω - A n k|}
        ≤ exp (-((n : ℝ) ^ β))) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      |∫ ω, X n k ω ∂(μ n) - A n k| ≤ C / Real.log (Real.log n) * A n k := by
  set C0 := Real.log (1 / (γ - 2)) / (1 - ξ) with hC0
  have hl := log_inv_delta_pos h0 h1
  refine ⟨C0 + 1, ?_⟩
  have hlim := (tendsto_rpow_mul_exp_neg_rpow (s := 3 / 2) hβ).const_mul B
  rw [mul_zero] at hlim
  filter_upwards [hA, hXT, htail, hT, K_two h0 h1 hξ1, K_ge h0 h1 hξ1 1,
    tendsto_loglog_nat.eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds hC1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with
    n hA hXT htail hT hK2 hK1 hLL hsmall hn k hk1 hkK
  obtain ⟨hAlo, hAT⟩ := hA k hk1 hkK
  have hn0 : (0:ℝ) < n := by linarith
  have hA0 : 0 < A n k := lt_of_lt_of_le (by positivity) hAlo
  have hK1' : (1 : ℝ) ≤ Khor γ ξ n := by exact_mod_cast hK1
  have hεn : 0 ≤ 1 / (2 * (Khor γ ξ n : ℝ)) := by positivity
  have hmain := abs_expect_sub_le (μ n) (hX n k) hA0.le hAT hεn (hXT k hk1 hkK)
  have hT0 : 0 ≤ T n := hA0.le.trans hAT
  set LL := Real.log (Real.log n) with hLLdef
  -- `ε_n = 1/(2K(n)) ≤ C₀/log log n`
  have hε : 1 / (2 * (Khor γ ξ n : ℝ)) ≤ C0 / LL := by
    rw [hC0, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [div_le_iff₀ hl] at hK2
    linarith
  -- `T exp(-n^β) ≤ A/log log n`
  have hLLn : LL ≤ n := by
    have h1 : Real.log (Real.log n) ≤ Real.log n := Real.log_le_self (Real.log_nonneg hn)
    have h2 : Real.log n ≤ n := Real.log_le_self hn0.le
    linarith
  have hT2 : T n * exp (-((n : ℝ) ^ β)) ≤ 1 / LL * A n k := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hLL]
    have hsq : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n * n := by
      rw [← Real.rpow_add hn0]; norm_num; ring
    have he := (exp_pos (-((n : ℝ) ^ β))).le
    calc T n * exp (-((n : ℝ) ^ β)) * LL ≤ B * n * exp (-((n : ℝ) ^ β)) * n := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hT he) hLLn hLL.le (by positivity)
      _ = B * ((n : ℝ) ^ (3 / 2 : ℝ) * exp (-((n : ℝ) ^ β))) * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show B * ((n : ℝ) ^ (3 / 2 : ℝ) * exp (-((n : ℝ) ^ β))) * (n : ℝ) ^ (1 / 2 : ℝ)
              = B * exp (-((n : ℝ) ^ β)) * ((n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring,
            hsq]; ring
      _ ≤ C1 * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn0.le _)
      _ ≤ A n k := hAlo
  have hTm : T n * (μ n).real {ω | 1 / (2 * (Khor γ ξ n : ℝ)) * A n k < |X n k ω - A n k|}
      ≤ T n * exp (-((n : ℝ) ^ β)) := mul_le_mul_of_nonneg_left (htail k hk1 hkK) hT0
  have : 1 / (2 * (Khor γ ξ n : ℝ)) * A n k ≤ C0 / LL * A n k :=
    mul_le_mul_of_nonneg_right hε hA0.le
  calc |∫ ω, X n k ω ∂(μ n) - A n k| ≤ C0 / LL * A n k + 1 / LL * A n k := by linarith
    _ = (C0 + 1) / LL * A n k := by ring

/-- Uniform upper bound `w̄_k ≤ S/(1+b)` for `k ≤ K(n)`, eventually (from
`eqn:wbar-uniform` and `eqn:deltaK-bound`); hence `w̄_k ≤ S` and
`w̄_k ≤ n` uniformly in `k ≤ K(n)`. -/
theorem wbar_le_unif (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ Khor γ ξ n,
      wb lam S G γ n k ≤ S n ∧ wb lam S G γ n k ≤ n := by
  obtain ⟨c1, c2, hc1, hc2, hb⟩ := wbar_bounds_S St
  have hδ := St.d0
  have hb0 := St.hb
  have hev : ∀ᶠ n : ℕ in atTop, c2 * (1 + b) ≤ exp (3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ) := by
    have := ((tendsto_logpow hξ0).const_mul_atTop (by positivity : 0 < 3 * (1 / 2) * (γ - 2) / 4))
    exact (tendsto_exp_atTop.comp this).eventually_ge_atTop _
  filter_upwards [hb, St.ev, S_pow_deltaK St hξ1 one_half_pos, hev] with n hb hn hSp hev k hk
  have hS0 : 0 < S n := by linarith [hn.2.1]
  have h1 : wb lam S G γ n k ≤ c2 * S n * S n ^ (-(1 / 2 * (γ - 2) ^ (Khor γ ξ n + 1))) := by
    refine (hb k).2.trans ?_
    rw [mul_assoc, ← Real.rpow_one_add' hS0.le (by
      have := pow_pos hδ (Khor γ ξ n + 1); have := pow_le_one₀ hδ.le St.d1.le (n := Khor γ ξ n + 1)
      linarith)]
    apply mul_le_mul_of_nonneg_left _ hc2.le
    apply Real.rpow_le_rpow_of_exponent_le hn.2.1
    have : (γ - 2) ^ (Khor γ ξ n + 1) ≤ (γ - 2) ^ (k + 1) :=
      pow_le_pow_of_le_one hδ.le St.d1.le (by omega)
    simp only [ex]; linarith
  have h2 : c2 * S n ^ (-(1 / 2 * (γ - 2) ^ (Khor γ ξ n + 1))) * (1 + b) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hSp hc2.le
    have h3 : c2 * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) * (1 + b) ≤ 1 := by
      calc c2 * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) * (1 + b)
          = c2 * (1 + b) * exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) := by ring
        _ ≤ exp (3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ) *
              exp (-(3 * (1 / 2) * (γ - 2) / 4 * Real.log n ^ ξ)) :=
            mul_le_mul_of_nonneg_right hev (exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h4 : wb lam S G γ n k * (1 + b) ≤ S n := by
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ 1 + b)
    nlinarith
  have hw0 : 0 ≤ wb lam S G γ n k :=
    (wbar_pos (by linarith [hn.2.2.2.2.1]) St.hG hS0 k).le
  constructor
  · nlinarith
  · nlinarith [hn.2.2.2.1]

/-- `thm:main-shells-uniform`, "In particular, uniformly in
`1 ≤ k ≤ K(n)`, `E[W_k] = w̄_k (1 + O(1/log log n))`": given
`0 ≤ W_k ≤ S` a.s. and the first display of the theorem (in the form
`P[|W_k - w̄_k| > ε_n w̄_k] ≤ exp(-n^β)` for `1 ≤ k ≤ K(n)`, `n` large,
some `β > 0`), there is `C` with `|E[W_k] - w̄_k| ≤ (C/log log n) w̄_k`
for all `1 ≤ k ≤ K(n)`, `n` large. -/
theorem expect_unif_W (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, ℕ → Ω n → ℝ) (hX : ∀ n k, Measurable (X n k))
    (hXS : ∀ᶠ n in atTop, ∀ k, ∀ᵐ ω ∂(μ n), 0 ≤ X n k ω ∧ X n k ω ≤ S n)
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      (μ n).real {ω | 1 / (2 * (Khor γ ξ n : ℝ)) * wb lam S G γ n k
        < |X n k ω - wb lam S G γ n k|} ≤ exp (-((n : ℝ) ^ β))) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      |∫ ω, X n k ω ∂(μ n) - wb lam S G γ n k| ≤ C / Real.log (Real.log n) * wb lam S G γ n k := by
  obtain ⟨C1, C2, hC1, hC2, hbn⟩ := wbar_bounds_n St
  refine expect_unif_generic St.d0 St.d1 hξ1 μ X hX S St.hb.le ?_ (fun n k => wb lam S G γ n k)
    hC1 ?_ ?_ hβ htail
  · filter_upwards [St.ev] with n hn using hn.2.2.2.1
  · filter_upwards [hbn, wbar_le_unif St hξ0 hξ1, St.ev] with n hbn hle hn k _ hkK
    refine ⟨le_trans ?_ (hbn k).1, (hle k hkK).1⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn.1 (ex_mem St.d0 St.d1 k).1) hC1.le
  · filter_upwards [hXS] with n h k _ _ using h k

/-- `thm:main-shells-uniform`, "the same argument with the deterministic
bound `|V(k)| ≤ n` gives the statement for the shell sizes":
`E|V(k)| = w̄_{k-1} (1 + O(1/log log n))` uniformly in `1 ≤ k ≤ K(n)`. -/
theorem expect_unif_V (St : Standing γ G a b lam S) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Y : ∀ n, ℕ → Ω n → ℝ) (hY : ∀ n k, Measurable (Y n k))
    (hYn : ∀ᶠ n in atTop, ∀ k, ∀ᵐ ω ∂(μ n), 0 ≤ Y n k ω ∧ Y n k ω ≤ n)
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      (μ n).real {ω | 1 / (2 * (Khor γ ξ n : ℝ)) * wb lam S G γ n (k - 1)
        < |Y n k ω - wb lam S G γ n (k - 1)|} ≤ exp (-((n : ℝ) ^ β))) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ Khor γ ξ n →
      |∫ ω, Y n k ω ∂(μ n) - wb lam S G γ n (k - 1)|
        ≤ C / Real.log (Real.log n) * wb lam S G γ n (k - 1) := by
  obtain ⟨C1, C2, hC1, hC2, hbn⟩ := wbar_bounds_n St
  refine expect_unif_generic St.d0 St.d1 hξ1 μ Y hY (fun n => (n : ℝ)) zero_le_one ?_
    (fun n k => wb lam S G γ n (k - 1)) hC1 ?_ ?_ hβ htail
  · filter_upwards with n using by rw [one_mul]
  · filter_upwards [hbn, wbar_le_unif St hξ0 hξ1, St.ev] with n hbn hle hn k _ hkK
    refine ⟨le_trans ?_ (hbn (k - 1)).1, (hle (k - 1) (by omega)).2⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn.1 (ex_mem St.d0 St.d1 (k - 1)).1) hC1.le
  · filter_upwards [hYn] with n h k _ _ using h k

end U5

end AsymShells

end ChungLuShells
