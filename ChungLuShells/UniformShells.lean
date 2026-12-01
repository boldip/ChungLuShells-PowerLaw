/-
  Checkable ingredients of the uniform (growing-horizon) shell theorem
  `thm:main-shells-uniform` and of the quantitative rate added to
  Lemma `lemma:uniform`:

  * the rate exponent `a = min(3-γ, (γ-2)/2)` is positive and bounds
    from below all four powers occurring in the error terms;
  * the rate exponent `b = (γ-2)/(γ-1)` lies in `(0,1)`;
  * the accuracy `ε̂ = 1/(8K²)` is admissible for Part 3
    (`0 < ε̂ ≤ 1/(8K)`) and gives `ε_K = 4K·ε̂ = 1/(2K)`;
  * the horizon bound (U1): if `K ≤ (1-η)·log log n / log(1/δ)` then
    `δ^(K+1) ≥ δ·(log n)^(-(1-η))`, stated abstractly for `y = log n`;
  * the comparison (U4): `δ(1-δ)/2 ≤ 1/8 < 1/(γ-1)`;
  * the uniform λ-factor bound of (U1): `|λ^(δ^k) - 1| ≤ |λ - 1|`,
    a corollary of the contraction in `Concentration.lean` because
    `δ^k ∈ (0,1]`.
-/
import Mathlib
import ChungLuShells.Concentration

open Real

namespace ChungLuShells

/-! ### The rate of Lemma `lemma:uniform` -/

/-- The rate exponent `a = min(3-γ, (γ-2)/2)` is positive on `(2,3)`. -/
theorem rate_exponent_pos {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    0 < min (3 - γ) ((γ - 2) / 2) :=
  lt_min (by linarith) (by linarith)

/-- `a` bounds from below all four powers occurring in the error terms
of the two halo lemmas: `1`, `3-γ`, `γ-2` and `(γ-2)/2`. -/
theorem rate_exponent_min {γ : ℝ} (h2 : 2 < γ) :
    min (3 - γ) ((γ - 2) / 2) ≤ 1 ∧
    min (3 - γ) ((γ - 2) / 2) ≤ 3 - γ ∧
    min (3 - γ) ((γ - 2) / 2) ≤ γ - 2 ∧
    min (3 - γ) ((γ - 2) / 2) ≤ (γ - 2) / 2 :=
  ⟨le_trans (min_le_left _ _) (by linarith),
   min_le_left _ _,
   le_trans (min_le_right _ _) (by linarith),
   min_le_right _ _⟩

/-- Consequently `θ^p ≤ θ^a` for `θ ∈ (0,1]` and any of the occurring
powers `p ≥ a`: a decreasing-base monotonicity, used to collapse every
error term to `C θ^a`. -/
theorem rate_rpow_le {θ a p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hap : a ≤ p) :
    θ ^ p ≤ θ ^ a :=
  Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 hap

/-- The rate exponent `b = (γ-2)/(γ-1)` lies in `(0,1)` on `(2,3)`. -/
theorem rate_b_mem {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    0 < (γ - 2) / (γ - 1) ∧ (γ - 2) / (γ - 1) < 1 := by
  have hg : (0:ℝ) < γ - 1 := by linarith
  constructor
  · exact div_pos (by linarith) hg
  · rw [div_lt_one hg]; linarith

/-! ### The accuracy `ε̂ = 1/(8K²)` of `thm:main-shells-uniform` -/

/-- `ε̂ = 1/(8K²)` is an admissible Part-3 accuracy for horizon `K ≥ 1`
(`0 < ε̂` and `ε̂ ≤ 1/(8K)`), and the accumulated error is
`ε_K = 4K·ε̂ = 1/(2K)`. -/
theorem uniform_accuracy {K : ℝ} (hK : 1 ≤ K) :
    0 < 1 / (8 * K ^ 2) ∧ 1 / (8 * K ^ 2) ≤ 1 / (8 * K) ∧
      4 * K * (1 / (8 * K ^ 2)) = 1 / (2 * K) := by
  have hK0 : (0:ℝ) < K := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · field_simp
    ring

/-! ### The horizon bound (U1) -/

/-- The horizon bound of (U1), stated abstractly with `y` in the role
of `log n`: if `0 < δ < 1`, `y > 1` and the natural number `K`
satisfies `K ≤ c · log y / log(1/δ)` (in the paper, `c = 1-η`), then
`δ^(K+1) ≥ δ · y^(-c)`.  This is the only place where the choice
`K(n) = ⌊(1-η) log log n / log(1/δ)⌋` enters the uniform proof. -/
theorem horizon_pow_ge {δ y c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hy : 1 < y) {K : ℕ}
    (hK : (K : ℝ) ≤ c * Real.log y / Real.log (1 / δ)) :
    δ * y ^ (-c) ≤ δ ^ (K + 1) := by
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hlog1δ : 0 < Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]; linarith
  -- from the hypothesis: K · log(1/δ) ≤ c · log y, i.e. -(c log y) ≤ K log δ
  have hK' : (K : ℝ) * Real.log (1 / δ) ≤ c * Real.log y := by
    rw [div_eq_mul_inv] at hK
    calc (K : ℝ) * Real.log (1 / δ)
        ≤ c * Real.log y * (Real.log (1 / δ))⁻¹ * Real.log (1 / δ) :=
          mul_le_mul_of_nonneg_right hK hlog1δ.le
      _ = c * Real.log y := by field_simp
  have hexp : -(c * Real.log y) ≤ (K : ℝ) * Real.log δ := by
    rw [one_div, Real.log_inv] at hK'
    nlinarith
  -- rewrite both sides through exp
  have hyc : y ^ (-c) = Real.exp (-(c * Real.log y)) := by
    rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < y)]
    ring_nf
  have hδK : (δ : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log δ) := by
    rw [← Real.rpow_natCast δ K, Real.rpow_def_of_pos hδ0]
    ring_nf
  have hmain : y ^ (-c) ≤ δ ^ K := by
    rw [hyc, hδK]
    exact Real.exp_le_exp.mpr hexp
  calc δ * y ^ (-c) ≤ δ * δ ^ K :=
        mul_le_mul_of_nonneg_left hmain hδ0.le
    _ = δ ^ (K + 1) := (pow_succ' δ K).symm

/-! ### The comparison (U4) -/

/-- The exponent comparison of (U4): `δ(1-δ)/2 ≤ 1/8 < 1/(γ-1)` for
`γ ∈ (2,3)`, `δ = γ-2` — so `w̄_k·w_max/w̄_{k+1}` grows polynomially,
uniformly in `k`. -/
theorem u4_exponent {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    (γ - 2) * (1 - (γ - 2)) / 2 ≤ 1 / 8 ∧ (1:ℝ) / 8 < 1 / (γ - 1) := by
  constructor
  · nlinarith [sq_nonneg (2 * (γ - 2) - 1)]
  · apply one_div_lt_one_div_of_lt (by linarith)
    linarith

/-! ### The uniform λ-factor bound of (U1) -/

/-- `|λ^(δ^k) - 1| ≤ |λ - 1|` for `λ ≥ 0`, `δ ∈ (0,1]` and every
`k ≥ 0`: the exponent `δ^k` lies in `(0,1]`, so this is the contraction
`abs_rpow_sub_one_le` of `Concentration.lean`.  It makes the closed
form of `w̄_k` uniform in `k` (point (U1) of the proof of
`thm:main-shells-uniform`). -/
theorem abs_rpow_pow_sub_one_le {lam δ : ℝ} (hl : 0 ≤ lam)
    (h0 : 0 < δ) (h1 : δ ≤ 1) (k : ℕ) :
    |lam ^ (δ ^ k) - 1| ≤ |lam - 1| :=
  abs_rpow_sub_one_le hl (pow_pos h0 k) (pow_le_one₀ h0.le h1)

end ChungLuShells
