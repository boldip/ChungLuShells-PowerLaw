/-
  The regime inequalities for γ ∈ (2,3) used in the martingale proof of
  Theorem `thm:main-shells-martingale`: the checks of the three theta-conditions of
  Lemma `lemma:uniform` (equivalently, of the hypothesis of Lemma
  `lemma:whalo` and of hypotheses (a), (b), (c) of Lemma
  `lemma:whaloweight`) in the base case and in the inductive step, and
  the estimate of the correction terms R'_k.
-/
import Mathlib

namespace ChungLuShells

/-- The key inequality of the regime: `(γ-1)(γ-2) < 2` for `γ ∈ (2,3)`.
Equivalently `1/(γ-1) > (γ-2)/2`, which is hypothesis (b) for the base
case `X = C` (the main clique). -/
theorem key_inequality {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    (γ - 1) * (γ - 2) < 2 := by nlinarith

/-- Base-case hypothesis (b): `1/(γ-1) > (γ-2)/2` for `γ ∈ (2,3)`. -/
theorem base_hyp_b {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    (γ - 2) / 2 < 1 / (γ - 1) := by
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

/-- Inductive-step hypothesis (b): `δ^(k+2)/2 < 1/(γ-1)` for all `k ≥ 0`,
where `δ = γ-2` (the paper's "easy induction"). -/
theorem step_hyp_b {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (γ - 2) ^ (k + 2) / 2 < 1 / (γ - 1) := by
  have hδ0 : (0:ℝ) < γ - 2 := by linarith
  have hδ1 : γ - 2 < 1 := by linarith
  have hpow : (γ - 2) ^ (k + 2) ≤ (γ - 2) ^ 2 :=
    pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
  have h2' : (γ - 2) ^ 2 / 2 < 1 / (γ - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  calc (γ - 2) ^ (k + 2) / 2 ≤ (γ - 2) ^ 2 / 2 := by linarith
    _ < 1 / (γ - 1) := h2'

/-- Inductive-step hypothesis (c): `1 - δ^(k+2)/2 > 1/(γ-1)` for all
`k ≥ 0`, where `δ = γ-2`. -/
theorem step_hyp_c {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    1 / (γ - 1) < 1 - (γ - 2) ^ (k + 2) / 2 := by
  have hδ0 : (0:ℝ) < γ - 2 := by linarith
  have hδ1 : γ - 2 < 1 := by linarith
  have hpow : (γ - 2) ^ (k + 2) ≤ (γ - 2) ^ 2 :=
    pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
  have h1 : 1 / (γ - 1) < 1 - (γ - 2) ^ 2 / 2 := by
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < γ - 1)]
    nlinarith
  linarith

/-- Base-case hypothesis (c): `1/(γ-1) < (4-γ)/2` for `γ ∈ (2,3)`, i.e.
`d_max = n^(1/(γ-1)) = o(W_0) = o(n^((4-γ)/2))`. -/
theorem base_hyp_c {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    1 / (γ - 1) < (4 - γ) / 2 := by
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ) < γ - 1) (by norm_num)]
  nlinarith

/-- The exponent comparison behind the correction-term estimate
`R'_k ≤ |B(k-1)| = o(w̄_k)`: `(3-γ)/2 < (4-γ)/2`, i.e.
`|C| = Θ(n^((3-γ)/2)) = o(w̄_0) = o(n^((4-γ)/2))`. -/
theorem base_corr_exponent {γ : ℝ} : (3 - γ) / 2 < (4 - γ) / 2 := by linarith

/-- The unified form of the second theta-condition check (second bullet of
Part 3 of the martingale proof, hypothesis (b)): `δ^(k+1)/2 < 1/(γ-1)` for all `k ≥ 0`,
covering the base case `δ/2` (`k = 0`) and the inductive cases at once. -/
theorem hyp_b_all {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (γ - 2) ^ (k + 1) / 2 < 1 / (γ - 1) := by
  have hδ0 : (0:ℝ) < γ - 2 := by linarith
  have hδ1 : γ - 2 < 1 := by linarith
  have hpow : (γ - 2) ^ (k + 1) ≤ (γ - 2) ^ 1 :=
    pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
  have hbase : (γ - 2) / 2 < 1 / (γ - 1) := base_hyp_b h2 h3
  calc (γ - 2) ^ (k + 1) / 2 ≤ (γ - 2) / 2 := by
        rw [pow_one] at hpow; linarith
    _ < 1 / (γ - 1) := hbase

/-- The identity used in the third bullet of Part 3 of the martingale
proof (hypothesis (c)):
`δ/(1+δ) = 1 - 1/(γ-1)` for `δ = γ-2`. -/
theorem delta_ratio_eq {γ : ℝ} (h2 : 2 < γ) :
    (γ - 2) / (1 + (γ - 2)) = 1 - 1 / (γ - 1) := by
  have h : γ - 1 ≠ 0 := by intro h; nlinarith [sub_eq_zero.mp h]
  rw [show (1:ℝ) + (γ - 2) = γ - 1 by ring]
  field_simp
  ring

/-- The third bullet of Part 3 of the martingale proof (hypothesis (c)
of Lemma `lemma:whaloweight`), exactly as in the paper: `δ^(k+1)/2 < δ/(1+δ) = 1 - 1/(γ-1)` for all `k ≥ 0`, "indeed
`δ^(k+1) ≤ δ`, and `δ/2 < δ/(1+δ)` since `δ < 1`". -/
theorem hyp_c_all {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (γ - 2) ^ (k + 1) / 2 < 1 - 1 / (γ - 1) := by
  have hδ0 : (0:ℝ) < γ - 2 := by linarith
  have hδ1 : γ - 2 < 1 := by linarith
  have hpow : (γ - 2) ^ (k + 1) ≤ (γ - 2) ^ 1 :=
    pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
  rw [pow_one] at hpow
  have hhalf : (γ - 2) / 2 < (γ - 2) / (1 + (γ - 2)) := by
    apply div_lt_div_of_pos_left hδ0 (by linarith) (by linarith)
  rw [delta_ratio_eq h2] at hhalf
  linarith

end ChungLuShells
