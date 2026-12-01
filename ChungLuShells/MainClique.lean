/-
  Theorem `thm:mainclique`: the size of the main clique.

  With `d_min = 1` the paper has `α = γ-1`, `w_max = n^(1/(γ-1))`
  and `S ∼ ((γ-1)/(γ-2)) n`.  The sufficient clique condition for the
  first `i` vertices is `w_max² · i^(2/(1-γ)) ≥ S` (i.e. `w_i² ≥ S`),
  which holds exactly for `i ≤ x_n = n S^(-(γ-1)/2)`, so that
  `|C̄_n| = ⌊x_n⌋` with the exact `S`.

  IDEALIZED `S`.  Items (1) and (2) below take `S` to be exactly
  `((γ-1)/(γ-2)) n`, its asymptotic value, for which
  `x_n = ((γ-2)/(γ-1))^((γ-1)/2) · n^((3-γ)/2)`.  The true `S` is
  smaller by `Θ(w_max)` (inequality `eqn:S-sharp` of the paper), which
  multiplies `x_n` by `1 + Θ(n^(-(γ-2)/(γ-1)))`, and taking the integer
  part adds a relative error `Θ(n^(-(3-γ)/2))`; this is why the theorem
  states the closed form only up to the factor
  `1 + O(n^(-min((γ-2)/(γ-1), (3-γ)/2)))`, and why the
  floor of the idealized value is not `|C̄_n|` when `γ < 1+√2`.  The
  sum-to-integral comparison giving `eqn:S-sharp` is not formalized.

  We verify: (1) the boundary evaluation (idealized `S`); (2) that the
  clique condition holds for positive `i` below the boundary and fails
  above it (idealized `S`), i.e. the set of `i` satisfying the condition
  is exactly an initial segment; (3) Remark `rem:imax-sharp`, which is
  stated for an arbitrary `x_n ≥ 0` and so holds for the exact `S`: the
  exact pairwise criterion `w_{k-1} w_k ≥ S`, equivalent to
  `k(k-1) ≤ x_n²`, admits `⌊x_n⌋` always, admits `⌊x_n⌋+1` exactly
  when `⌊x_n⌋(1-2f) ≤ f²` (`f` the fractional part of `x_n`), and
  never admits `⌊x_n⌋+2`.
-/
import Mathlib

open Real

namespace ChungLuShells

variable {γ n : ℝ}

/-- The leading-order main-clique size, as a function of `n` and `γ`:
the threshold `x_n` computed with the idealized `S = ((γ-1)/(γ-2)) n`
(see the module header). -/
noncomputable def cliqueBound (γ n : ℝ) : ℝ :=
  ((γ - 2) / (γ - 1)) ^ ((γ - 1) / 2) * n ^ ((3 - γ) / 2)

/-- Boundary identity: at `i = cliqueBound γ n` the clique condition is
an equality, `K² · i^(2/(1-γ)) = S`, where `K = n^(1/(γ-1))` and
`S = ((γ-1)/(γ-2)) n` (idealized `S`, see the module header). -/
theorem clique_boundary (h2 : 2 < γ) (h3 : γ < 3) (hn : 0 < n) :
    (n ^ (1 / (γ - 1))) ^ (2:ℝ) * (cliqueBound γ n) ^ (2 / (1 - γ))
      = (γ - 1) / (γ - 2) * n := by
  have hd : (0:ℝ) < γ - 2 := by linarith
  have hg : (0:ℝ) < γ - 1 := by linarith
  have hg' : γ - 1 ≠ 0 := ne_of_gt hg
  have hc : (0:ℝ) < (γ - 2) / (γ - 1) := div_pos hd hg
  have h1γ : 1 - γ ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
  unfold cliqueBound
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hn.le _)]
  rw [← Real.rpow_mul hn.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hn.le]
  have e1 : (γ - 1) / 2 * (2 / (1 - γ)) = -1 := by field_simp; ring
  have e2 : 1 / (γ - 1) * 2 + (3 - γ) / 2 * (2 / (1 - γ)) = 1 := by
    field_simp; ring
  calc n ^ (1 / (γ - 1) * 2) *
        (((γ - 2) / (γ - 1)) ^ ((γ - 1) / 2 * (2 / (1 - γ))) *
          n ^ ((3 - γ) / 2 * (2 / (1 - γ))))
      = ((γ - 2) / (γ - 1)) ^ (-1 : ℝ) *
          (n ^ (1 / (γ - 1) * 2) * n ^ ((3 - γ) / 2 * (2 / (1 - γ)))) := by
        rw [e1]; ring
    _ = ((γ - 2) / (γ - 1)) ^ (-1 : ℝ) * n ^ (1:ℝ) := by
        rw [← Real.rpow_add hn, e2]
    _ = (γ - 1) / (γ - 2) * n := by
        rw [Real.rpow_neg_one, inv_div, Real.rpow_one]

/-- Monotonicity: for `0 < i ≤ cliqueBound γ n` the clique condition
`K² · i^(2/(1-γ)) ≥ S` holds (the exponent `2/(1-γ)` is negative, so the
left-hand side is decreasing in `i`). -/
theorem clique_cond_of_le (h2 : 2 < γ) (h3 : γ < 3) (hn : 0 < n)
    {i : ℝ} (hi0 : 0 < i) (hi : i ≤ cliqueBound γ n) :
    (γ - 1) / (γ - 2) * n ≤ (n ^ (1 / (γ - 1))) ^ (2:ℝ) * i ^ (2 / (1 - γ)) := by
  have hd : (0:ℝ) < γ - 2 := by linarith
  have hg : (0:ℝ) < γ - 1 := by linarith
  have hb : 0 < cliqueBound γ n := by
    unfold cliqueBound
    positivity
  have hexp : 2 / (1 - γ) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hmono : (cliqueBound γ n) ^ (2 / (1 - γ)) ≤ i ^ (2 / (1 - γ)) := by
    rcases eq_or_lt_of_le hi with h | h
    · rw [h]
    · exact le_of_lt (Real.rpow_lt_rpow_of_neg hi0 h hexp)
  calc (γ - 1) / (γ - 2) * n
      = (n ^ (1 / (γ - 1))) ^ (2:ℝ) * (cliqueBound γ n) ^ (2 / (1 - γ)) :=
        (clique_boundary h2 h3 hn).symm
    _ ≤ (n ^ (1 / (γ - 1))) ^ (2:ℝ) * i ^ (2 / (1 - γ)) := by
        have : (0:ℝ) ≤ (n ^ (1 / (γ - 1))) ^ (2:ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hmono this

/-- Conversely, above the boundary the clique condition fails. -/
theorem clique_cond_fails_of_gt (h2 : 2 < γ) (h3 : γ < 3) (hn : 0 < n)
    {i : ℝ} (hi : cliqueBound γ n < i) :
    (n ^ (1 / (γ - 1))) ^ (2:ℝ) * i ^ (2 / (1 - γ)) < (γ - 1) / (γ - 2) * n := by
  have hd : (0:ℝ) < γ - 2 := by linarith
  have hg : (0:ℝ) < γ - 1 := by linarith
  have hb : 0 < cliqueBound γ n := by unfold cliqueBound; positivity
  have hexp : 2 / (1 - γ) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hmono : i ^ (2 / (1 - γ)) < (cliqueBound γ n) ^ (2 / (1 - γ)) :=
    Real.rpow_lt_rpow_of_neg hb hi hexp
  calc (n ^ (1 / (γ - 1))) ^ (2:ℝ) * i ^ (2 / (1 - γ))
      < (n ^ (1 / (γ - 1))) ^ (2:ℝ) * (cliqueBound γ n) ^ (2 / (1 - γ)) := by
        have : (0:ℝ) < (n ^ (1 / (γ - 1))) ^ (2:ℝ) := by positivity
        exact mul_lt_mul_of_pos_left hmono this
    _ = (γ - 1) / (γ - 2) * n := clique_boundary h2 h3 hn

/-! ### Remark `rem:imax-sharp` -/

/-- `k = ⌊x⌋+2` never satisfies `k(k-1) ≤ x²`: the paper's identity
`(⌊x⌋+2)(⌊x⌋+1) - x² = ⌊x⌋(3-2f) + 2 - f² > 0` with `f = x - ⌊x⌋`. -/
theorem imax_plus_two_fails {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 < ((⌊x⌋₊ : ℝ) + 2) * ((⌊x⌋₊ : ℝ) + 1) := by
  set m : ℝ := (⌊x⌋₊ : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hf0 : 0 ≤ x - m := sub_nonneg.mpr (Nat.floor_le hx)
  have hf1 : x - m < 1 := by
    have h := Nat.lt_floor_add_one x
    rw [← hm] at h
    linarith
  -- (m+2)(m+1) - x² = m(3-2f) + 2 - f²  with  f = x - m
  have key : (m + 2) * (m + 1) - x ^ 2
      = m * (3 - 2 * (x - m)) + (2 - (x - m) ^ 2) := by ring
  have h1 : 0 ≤ m * (3 - 2 * (x - m)) := by nlinarith
  have h2 : 0 < 2 - (x - m) ^ 2 := by nlinarith
  nlinarith

/-- `k = ⌊x⌋+1` satisfies `k(k-1) ≤ x²` if and only if
`⌊x⌋(1-2f) ≤ f²` with `f = x - ⌊x⌋`: the paper's identity
`x² - (⌊x⌋+1)⌊x⌋ = f² - ⌊x⌋(1-2f)`. -/
theorem imax_plus_one_iff (x : ℝ) :
    ((⌊x⌋₊ : ℝ) + 1) * (⌊x⌋₊ : ℝ) ≤ x ^ 2
      ↔ (⌊x⌋₊ : ℝ) * (1 - 2 * (x - ⌊x⌋₊)) ≤ (x - ⌊x⌋₊) ^ 2 := by
  set m : ℝ := (⌊x⌋₊ : ℝ)
  have key : x ^ 2 - (m + 1) * m = (x - m) ^ 2 - m * (1 - 2 * (x - m)) := by
    ring
  constructor <;> intro h <;> nlinarith

/-- In particular `⌊x⌋+1` qualifies whenever the fractional part is at
least `1/2`. -/
theorem imax_plus_one_of_half {x : ℝ} (hf : 1 / 2 ≤ x - ⌊x⌋₊) :
    ((⌊x⌋₊ : ℝ) + 1) * (⌊x⌋₊ : ℝ) ≤ x ^ 2 := by
  rw [imax_plus_one_iff]
  have hm0 : (0:ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ChungLuShells
