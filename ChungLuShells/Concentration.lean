/-
  Numeric and elementary ingredients of the martingale proof of
  Theorem `thm:main-shells-martingale` (the concentration argument of
  `paper-martingale.tex`):

  * the exponent `β_k = 1 - δ^(k+2)/2 - 1/(γ-1)` of the one-step
    Bernstein/Chernoff bound is positive (hypothesis (c) of Lemma `lemma:whaloweight` in disguise);
  * one exploration step has conditional variance at most `d_max`
    times its conditional mean (stated as the underlying deterministic
    inequality on sums of `w_v² q_v (1-q_v)`);
  * the contraction `|x^δ - 1| ≤ |x - 1|` used to transfer the
    inductive error through the recursion `w̄_{k+1} = Γ S^(3-γ) w̄_k^δ`;
  * the bookkeeping of the auxiliary constants of Part 3: with
    `ε_k = 4k ε̂`, `k ≤ K-1` and `0 < ε̂ ≤ 1/(8K)`, the conditional-mean
    bias `ε_k + (2+ε_k) ε̂` stays below `1/2`, and the one-step error
    chain closes at `ε_k + 4ε̂ = ε_{k+1}`.
-/
import Mathlib
import ChungLuShells.Hypotheses

open Real

namespace ChungLuShells

/-- The exponent of the one-step concentration bound is positive:
`0 < 1 - δ^(k+2)/2 - 1/(γ-1)` for `γ ∈ (2,3)`, `δ = γ-2`, `k ≥ 0`.
This is the inequality that makes the conditional Chernoff bound
`exp(-ε² w̄_{k+1}/(6 d_max))` superpolynomially small. -/
theorem bernstein_exponent_pos {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    0 < 1 - (γ - 2) ^ (k + 2) / 2 - 1 / (γ - 1) := by
  have h := step_hyp_c h2 h3 k
  linarith

/-- One exploration step has conditional variance at most `b` times its
conditional mean: for weights `0 ≤ w i ≤ b` and probabilities
`0 ≤ q i ≤ 1`,  `∑ (w i)² q i (1 - q i) ≤ b ∑ w i q i`.
(The left side is the variance of `∑ w i · Ber(q i)` for independent
Bernoulli indicators, the right side is `b` times its mean.) -/
theorem step_variance_le {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (b : ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hwb : ∀ i ∈ s, w i ≤ b)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1) :
    ∑ i ∈ s, w i ^ 2 * (q i * (1 - q i)) ≤ b * ∑ i ∈ s, w i * q i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hqq : q i * (1 - q i) ≤ q i := by nlinarith [hq0 i hi, hq1 i hi]
  calc w i ^ 2 * (q i * (1 - q i))
      ≤ w i ^ 2 * q i := mul_le_mul_of_nonneg_left hqq (sq_nonneg (w i))
    _ = w i * (w i * q i) := by ring
    _ ≤ b * (w i * q i) :=
        mul_le_mul_of_nonneg_right (hwb i hi)
          (mul_nonneg (hw0 i hi) (hq0 i hi))

/-- The contraction used in the inductive step of the martingale proof:
`|x^δ - 1| ≤ |x - 1|` for every `x ≥ 0` and `0 < δ ≤ 1`.  It transfers
the relative error of `W_k/w̄_k` to that of `(W_k/w̄_k)^δ` without
amplification. -/
theorem abs_rpow_sub_one_le {x δ : ℝ} (hx : 0 ≤ x) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    |x ^ δ - 1| ≤ |x - 1| := by
  rcases le_or_gt 1 x with hx1 | hx1
  · -- here 1 ≤ x^δ ≤ x
    have ha : 1 ≤ x ^ δ := by
      calc (1:ℝ) = x ^ (0:ℝ) := (Real.rpow_zero x).symm
        _ ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx1 h0.le
    have hb : x ^ δ ≤ x := by
      calc x ^ δ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 h1
        _ = x := Real.rpow_one x
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · -- here x ≤ x^δ ≤ 1
    have hb : x ^ δ ≤ 1 := Real.rpow_le_one hx hx1.le h0.le
    have ha : x ≤ x ^ δ := by
      rcases eq_or_lt_of_le hx with h | hxpos
      · rw [← h, Real.zero_rpow (ne_of_gt h0)]
      · calc x = x ^ (1:ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_ge hxpos hx1.le h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-! ### The auxiliary constants of Part 3 of the martingale proof -/

/-- The conditional-mean bias stays below `1/2`: for `ε_k = 4kε̂`,
`0 ≤ k ≤ K-1`, `K ≥ 1` and `0 < ε̂ ≤ 1/(8K)`,
`ε_k + (2+ε_k) ε̂ ≤ (4k+5/2)/(8K) ≤ (4K-3/2)/(8K) < 1/2`
(the "In particular" step after the bias bound). -/
theorem eps_bias_lt_half {K k ε : ℝ} (hK : 1 ≤ K) (hk0 : 0 ≤ k)
    (hk : k ≤ K - 1) (hε0 : 0 < ε) (hεK : ε ≤ 1 / (8 * K)) :
    4 * k * ε + (2 + 4 * k * ε) * ε < 1 / 2 := by
  have h8K : 8 * K * ε ≤ 1 := by
    rw [div_eq_mul_inv, one_mul] at hεK
    calc 8 * K * ε ≤ 8 * K * (8 * K)⁻¹ := by
          apply mul_le_mul_of_nonneg_left hεK (by positivity)
      _ = 1 := by field_simp
  have h1 : 4 * k * ε ≤ 1 / 2 - 4 * ε := by nlinarith
  have h2 : 4 * k * ε * ε ≤ (1 / 2 - 4 * ε) * ε := by nlinarith
  nlinarith

/-- The error chain of Part 3 closes at `4ε̂`: under the same
hypotheses, `3 + 2ε_k + (2+ε_k) ε̂ ≤ 4`, "indeed `2ε_k ≤ 1 - 1/K` and
`(2+ε_k) ε̂ ≤ (5/2)/(8K) < 1/K`". -/
theorem eps_chain_le_four {K k ε : ℝ} (hK : 1 ≤ K) (hk0 : 0 ≤ k)
    (hk : k ≤ K - 1) (hε0 : 0 < ε) (hεK : ε ≤ 1 / (8 * K)) :
    3 + 2 * (4 * k * ε) + (2 + 4 * k * ε) * ε ≤ 4 := by
  have hKpos : (0:ℝ) < K := by linarith
  have h8K : 8 * K * ε ≤ 1 := by
    rw [div_eq_mul_inv, one_mul] at hεK
    calc 8 * K * ε ≤ 8 * K * (8 * K)⁻¹ := by
          apply mul_le_mul_of_nonneg_left hεK (by positivity)
      _ = 1 := by field_simp
  -- 2ε_k = 8kε ≤ 8(K-1)ε ≤ 1 - 1/K
  have hek : 2 * (4 * k * ε) ≤ 1 - 1 / K := by
    have h1 : 8 * k * ε ≤ 8 * (K - 1) * ε := by nlinarith
    have h2 : 8 * (K - 1) * ε ≤ (K - 1) / K := by
      rw [div_eq_mul_inv]
      nlinarith [mul_pos hKpos hε0, inv_pos.mpr hKpos,
        mul_inv_cancel₀ (ne_of_gt hKpos)]
    have h3 : (K - 1) / K = 1 - 1 / K := by field_simp
    linarith
  -- (2+ε_k)ε ≤ (5/2)ε ≤ (5/2)/(8K) < 1/K
  have hcross : (2 + 4 * k * ε) * ε ≤ 1 / K := by
    have hek' : 4 * k * ε ≤ 1 / 2 := by nlinarith
    have h1 : (2 + 4 * k * ε) * ε ≤ (5 / 2) * ε := by nlinarith
    have h2 : (5 / 2) * ε ≤ (5 / 2) / (8 * K) := by
      rw [div_eq_mul_one_div ((5:ℝ) / 2) (8 * K)]
      exact mul_le_mul_of_nonneg_left hεK (by norm_num)
    have h3 : (5 / 2) / (8 * K) ≤ 1 / K := by
      rw [div_le_div_iff₀ (by positivity) hKpos]
      nlinarith
    linarith
  have hKinv : 0 < 1 / K := by positivity
  linarith

/-- The full one-step error chain of Part 3, exactly as displayed in
the paper: `ε̂ (1 + ε_k + (2+ε_k) ε̂) + (ε_k + (2+ε_k) ε̂)
= ε_k + (3 + 2ε_k + (2+ε_k) ε̂) ε̂ ≤ ε_k + 4ε̂ = ε_{k+1}`. -/
theorem eps_chain_total {K k ε : ℝ} (hK : 1 ≤ K) (hk0 : 0 ≤ k)
    (hk : k ≤ K - 1) (hε0 : 0 < ε) (hεK : ε ≤ 1 / (8 * K)) :
    ε * (1 + 4 * k * ε + (2 + 4 * k * ε) * ε)
        + (4 * k * ε + (2 + 4 * k * ε) * ε)
      ≤ 4 * (k + 1) * ε := by
  have h := eps_chain_le_four hK hk0 hk hε0 hεK
  nlinarith

end ChungLuShells
