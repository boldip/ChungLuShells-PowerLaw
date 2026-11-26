/-
  Exponent identities of the section "The halo of the central clique"
  (`sec:halocentralclique`): the displayed exponent computations inside
  the variance/Chebyshev arguments of Theorems `thm:central-halo-size`
  and `thm:central-halo-weight`, and the tail-sum exponent for
  `∑_{i>h_n} w_i²`.
-/
import Mathlib

namespace ChungLuShells

/-- The quadratic `2γ² - 9γ + 11` is positive for every real `γ`:
its discriminant is `81 - 88 = -7 < 0` (in the proof we complete the
square at `γ = 9/4`). -/
theorem central_halo_quadratic_pos (γ : ℝ) : 0 < 2 * γ ^ 2 - 9 * γ + 11 := by
  nlinarith [sq_nonneg (γ - 9 / 4)]

/-- The Chebyshev exponent in the proof of Theorem `thm:central-halo-size`:
`1 - (γ-2)²/2 - (5-γ)/4 = (3-γ)(2γ-3)/4`, and it is positive on `(2,3)`. -/
theorem central_halo_size_exponent {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    1 - (γ - 2) ^ 2 / 2 - (5 - γ) / 4 = (3 - γ) * (2 * γ - 3) / 4 ∧
      0 < (3 - γ) * (2 * γ - 3) / 4 := by
  refine ⟨by ring, ?_⟩
  have h1 : (0:ℝ) < 3 - γ := by linarith
  have h2' : (0:ℝ) < 2 * γ - 3 := by linarith
  positivity

/-- The Chebyshev exponent in the proof of Theorem
`thm:central-halo-weight`:
`1 - (γ-2)²/2 - (5-γ)/4 - (3-γ)(γ-2)/(γ-1) = (3-γ)(2γ²-9γ+11)/(4(γ-1))`,
and it is positive on `(2,3)` because the quadratic has negative
discriminant. -/
theorem central_halo_weight_exponent {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    1 - (γ - 2) ^ 2 / 2 - (5 - γ) / 4 - (3 - γ) * (γ - 2) / (γ - 1)
        = (3 - γ) * (2 * γ ^ 2 - 9 * γ + 11) / (4 * (γ - 1)) ∧
      0 < (3 - γ) * (2 * γ ^ 2 - 9 * γ + 11) / (4 * (γ - 1)) := by
  have hg : (0:ℝ) < γ - 1 := by linarith
  constructor
  · field_simp
    ring
  · exact div_pos (mul_pos (by linarith) (central_halo_quadratic_pos γ))
      (by linarith)

/-- The variance/mean exponent in the LLN for the weight of the
certified-clique halo (Chebyshev step of `thm:central-halo-weight`):
`(γ-2)/(γ-1) - 1 + (γ-2)²/2 = -(3-γ)(γ²-2γ+2)/(2(γ-1))`, and it is
negative on `(2,3)` (the quadratic `γ²-2γ+2 = (γ-1)²+1` is positive). -/
theorem certified_halo_weight_var_exponent {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    (γ - 2) / (γ - 1) - 1 + (γ - 2) ^ 2 / 2
        = -((3 - γ) * (γ ^ 2 - 2 * γ + 2) / (2 * (γ - 1))) ∧
      (γ - 2) / (γ - 1) - 1 + (γ - 2) ^ 2 / 2 < 0 := by
  have hg : (0:ℝ) < γ - 1 := by linarith
  have hq : (0:ℝ) < γ ^ 2 - 2 * γ + 2 := by nlinarith [sq_nonneg (γ - 1)]
  have hid : (γ - 2) / (γ - 1) - 1 + (γ - 2) ^ 2 / 2
      = -((3 - γ) * (γ ^ 2 - 2 * γ + 2) / (2 * (γ - 1))) := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid, neg_lt_zero]
  exact div_pos (mul_pos (by linarith) hq) (by linarith)

/-- The exponent of the tail sum `∑_{i>h_n} w_i²` with
`h_n = Θ(n^(3-γ))` (sum-to-integral step of `thm:central-halo-weight`):
`2/(γ-1) + (3-γ)(1 - 2/(γ-1)) = 1 + (3-γ)(γ-2)/(γ-1)`. -/
theorem central_halo_tail_sum_exponent {γ : ℝ} (h : γ ≠ 1) :
    2 / (γ - 1) + (3 - γ) * (1 - 2 / (γ - 1))
      = 1 + (3 - γ) * (γ - 2) / (γ - 1) := by
  have h' : γ - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

end ChungLuShells
