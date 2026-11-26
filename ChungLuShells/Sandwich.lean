/-
  The pointwise inequalities and integral evaluations of the sandwich
  bounds of the halo section (Chiara's Lemma `lemma:whalo` and the new
  proof of Lemma `lemma:whaloweight`), stated exactly as they are used
  in the paper:

  * Lemma `lemma:whalo`:
    - Step 2:  `1 - p ≤ exp (-p)` for every real `p` (Case B);
    - Step 4:  the waste function `g(x) = x - (1 - exp (-x))` satisfies
      `0 ≤ g`, `g(x) ≤ x` (because `1 - e^(-x) ≥ 0`) and `g(x) ≤ x²/2`
      (because `e^(-x) ≤ 1 - x + x²/2` for `x ≥ 0`); hence `g ≤ h` with
      `h(x) = min (x, x²/2)`, and `h` is nondecreasing on `[0,∞)`;
    - Step 5:  the light-vertex integral `∫_1^T y^(2-γ) dy ≤ T^(3-γ)/(3-γ)`
      and the heavy-vertex integral `∫_T^∞ y^(1-γ) dy = T^(2-γ)/(γ-2)`;
      their combination produces the constant
      `C_γ = (γ-1)(1/(γ-2) + 1/(2(3-γ)))`, and the final rewriting is
      `S (W/S)^(γ-1) = W (W/S)^(γ-2)`.
  * Lemma `lemma:whaloweight`, Step 2 (light vertices):
    - `log (1-p) ≥ -p - p²` on `[0, 1/2]` (the paper's function
      `ψ(p) = log(1-p) + p + p²`, with `ψ(0) = 0` and
      `ψ'(p) = p(1-2p)/(1-p) ≥ 0` on `[0,1/2]`);
    - `1 - exp (-ε) ≤ min 1 ε` for `ε ≥ 0`.

  The sum-to-integral comparison of Step 4 (for a nonincreasing
  integrand) and the probabilistic layer stay on paper; what is
  verified here is every inequality those steps consume.
-/
import Mathlib

open Real MeasureTheory Set

namespace ChungLuShells

/-! ### Step 2 of Lemma `lemma:whalo`: the two pointwise bounds -/

/-- `1 - p ≤ exp (-p)` for every real `p`: the inequality behind both
Case B of the lower bound (applied to each factor `1 - p_{uv}`) and the
nonnegativity of the waste function `g`. -/
theorem one_sub_le_exp_neg (p : ℝ) : 1 - p ≤ exp (-p) := by
  have h := Real.add_one_le_exp (-p)
  linarith

/-! ### Step 4 of Lemma `lemma:whalo`: the waste function `g` -/

/-- The waste function `g(x) = x - (1 - e^(-x))` of Step 3. -/
noncomputable def gfun (x : ℝ) : ℝ := x - (1 - exp (-x))

/-- `g ≥ 0` (so the sum of the `g(x_v)` can be extended to all
vertices). -/
theorem gfun_nonneg (x : ℝ) : 0 ≤ gfun x := by
  have h := one_sub_le_exp_neg x
  unfold gfun
  linarith

/-- `g(x) ≤ x` for `x ≥ 0`, "because `1 - e^(-x) ≥ 0`". -/
theorem gfun_le_self {x : ℝ} (hx : 0 ≤ x) : gfun x ≤ x := by
  have h : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold gfun
  linarith

/-- `e^(-x) ≤ 1 - x + x²/2` for `x ≥ 0` (the quadratic upper bound
quoted in Step 4). Proof: the difference vanishes at `0` and has
nonnegative derivative `-1 + x + e^(-x) ≥ 0` (by `1 - x ≤ e^(-x)`). -/
theorem exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  set F : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - exp (-t) with hF_def
  have hderiv : ∀ y : ℝ, HasDerivAt F (-1 + y + exp (-y)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
      have := (hasDerivAt_id y).const_sub (1 : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
      have := (hasDerivAt_pow 2 y).div_const 2
      simpa [mul_comm] using this
    have h3 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-y)) y := by
      have h := ((hasDerivAt_id y).neg).exp
      rw [mul_neg_one] at h
      exact h
    have h12 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + y) y := h1.add h2
    have h123 := h12.sub h3
    rw [show -1 + y - -exp (-y) = -1 + y + exp (-y) by ring] at h123
    exact h123
  have hdiff : Differentiable ℝ F := fun y => (hderiv y).differentiableAt
  have hmono : Monotone F := by
    apply monotone_of_deriv_nonneg hdiff
    intro y
    rw [(hderiv y).deriv]
    have := one_sub_le_exp_neg y
    linarith
  have hF0 : F 0 = 0 := by simp [hF_def]
  have := hmono hx
  rw [hF0] at this
  simpa [hF_def] using this

/-- `g(x) ≤ x²/2` for `x ≥ 0`, the other half of `g ≤ h`. -/
theorem gfun_le_sq_half {x : ℝ} (hx : 0 ≤ x) : gfun x ≤ x ^ 2 / 2 := by
  have h := exp_neg_le_one_sub_add_sq hx
  unfold gfun
  linarith

/-- The majorant `h(x) = min (x, x²/2)` of Step 4. -/
noncomputable def hfun (x : ℝ) : ℝ := min x (x ^ 2 / 2)

/-- `g ≤ h` on `[0,∞)`. -/
theorem gfun_le_hfun {x : ℝ} (hx : 0 ≤ x) : gfun x ≤ hfun x :=
  le_min (gfun_le_self hx) (gfun_le_sq_half hx)

/-- `h` is nondecreasing on `[0,∞)` (used for the comparison between
the sum and the integral in Step 4). -/
theorem hfun_monotoneOn : MonotoneOn hfun (Ici (0 : ℝ)) := by
  intro a ha b _ hab
  unfold hfun
  apply min_le_min hab
  have ha' : (0 : ℝ) ≤ a := ha
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  linarith

/-! ### Step 5 of Lemma `lemma:whalo`: light and heavy vertices -/

/-- The light-vertex integral: `∫_1^T y^(2-γ) dy ≤ T^(3-γ)/(3-γ)` for
`γ < 3` and `T ≥ 1` (the paper bounds `[y^(3-γ)/(3-γ)]_1^T` by its
upper boundary term). -/
theorem light_integral_le {γ T : ℝ} (h3 : γ < 3) (_hT : 1 ≤ T) :
    ∫ y in (1 : ℝ)..T, y ^ (2 - γ) ≤ T ^ (3 - γ) / (3 - γ) := by
  have h3γ : (0 : ℝ) < 3 - γ := by linarith
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - γ))]
  rw [show (2 : ℝ) - γ + 1 = 3 - γ by ring, Real.one_rpow]
  rw [div_le_div_iff_of_pos_right h3γ]
  linarith

/-- The heavy-vertex integral: `∫_T^∞ y^(1-γ) dy = T^(2-γ)/(γ-2)` for
`γ > 2` and `T > 0`. -/
theorem heavy_integral_eq {γ T : ℝ} (h2 : 2 < γ) (hT : 0 < T) :
    ∫ y in Ioi T, y ^ (1 - γ) = T ^ (2 - γ) / (γ - 2) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : 1 - γ < -1) hT]
  rw [show (1 : ℝ) - γ + 1 = 2 - γ by ring]
  rw [show (2 : ℝ) - γ = -(γ - 2) by ring, div_neg, neg_div, neg_neg]

/-- The constant of Lemma `lemma:whalo`:
`C_γ = (γ-1)(1/(γ-2) + 1/(2(3-γ)))`. -/
noncomputable def Cγ (γ : ℝ) : ℝ := (γ - 1) * (1 / (γ - 2) + 1 / (2 * (3 - γ)))

/-- `C_γ > 0` on `(2,3)`. -/
theorem Cγ_pos {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) : 0 < Cγ γ := by
  unfold Cγ
  have ha : (0 : ℝ) < γ - 2 := by linarith
  have hb : (0 : ℝ) < 2 * (3 - γ) := by linarith
  have hc : (0 : ℝ) < γ - 1 := by linarith
  positivity

/-- Adding the two integral bounds of Step 5 produces `C_γ`:
`(γ-1) (A/(2(3-γ)) + A/(γ-2)) = C_γ A`. -/
theorem Cγ_combine (γ A : ℝ) :
    (γ - 1) * (A / (2 * (3 - γ)) + A / (γ - 2)) = Cγ γ * A := by
  unfold Cγ
  ring

/-- The final rewriting of Step 5:
`S (W/S)^(γ-1) = W (W/S)^(γ-2)` for `W, S > 0`. -/
theorem final_rewrite {W S : ℝ} (γ : ℝ) (hW : 0 < W) (hS : 0 < S) :
    S * (W / S) ^ (γ - 1) = W * (W / S) ^ (γ - 2) := by
  have hq : (0 : ℝ) < W / S := div_pos hW hS
  have h1 : (W / S) ^ (γ - 1) = (W / S) ^ (γ - 2) * (W / S) := by
    rw [← Real.rpow_add_one (ne_of_gt hq)]
    congr 1
    ring
  have hS' : S ≠ 0 := ne_of_gt hS
  have hSW : S * (W / S) = W := by field_simp
  calc S * (W / S) ^ (γ - 1)
      = S * ((W / S) ^ (γ - 2) * (W / S)) := by rw [h1]
    _ = (S * (W / S)) * (W / S) ^ (γ - 2) := by ring
    _ = W * (W / S) ^ (γ - 2) := by rw [hSW]

/-! ### Step 2 of Lemma `lemma:whaloweight`: the light vertices -/

/-- `log (1-p) ≥ -p - p²` on `[0, 1/2]`: the paper's function
`ψ(p) = log(1-p) + p + p²` has `ψ(0) = 0` and
`ψ'(p) = -1/(1-p) + 1 + 2p = p(1-2p)/(1-p) ≥ 0` on `[0, 1/2]`. -/
theorem neg_add_sq_le_log_one_sub {p : ℝ} (h0 : 0 ≤ p) (h2 : p ≤ 1 / 2) :
    -p - p ^ 2 ≤ Real.log (1 - p) := by
  set ψ : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 with hψ_def
  have hderiv : ∀ y ∈ Ioo (-(1:ℝ)/2) (1/2 : ℝ),
      HasDerivAt ψ (-(1 / (1 - y)) + 1 + 2 * y) y := by
    intro y hy
    have hy1 : 1 - y ≠ 0 := by
      have := hy.2
      intro h
      have : y = 1 := by linarith [sub_eq_zero.mp h]
      linarith [hy.2]
    have hinner : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
      have := (hasDerivAt_id y).const_sub (1 : ℝ)
      simpa using this
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 / (1 - y))) y := by
      have h := hinner.log hy1
      rw [show (-1 : ℝ) / (1 - y) = -(1 / (1 - y)) by ring] at h
      exact h
    have hid : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      simpa [mul_comm] using hasDerivAt_pow 2 y
    have hsum := (hlog.add hid).add hsq
    rw [show -(1 / (1 - y)) + 1 + 2 * y = -(1 / (1 - y)) + 1 + 2 * y from rfl] at hsum
    exact hsum
  have hmono : MonotoneOn ψ (Icc 0 (1 / 2 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · -- continuity on the closed interval
      apply ContinuousOn.add
      apply ContinuousOn.add
      · apply ContinuousOn.log (by fun_prop)
        intro t ht
        have := ht.2
        intro h
        have : t = 1 := by linarith [sub_eq_zero.mp h]
        linarith
      · fun_prop
      · fun_prop
    · -- differentiability on the interior
      intro y hy
      rw [interior_Icc] at hy
      exact (hderiv y ⟨by linarith [hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
    · -- nonnegative derivative on the interior
      intro y hy
      rw [interior_Icc] at hy
      have hd := hderiv y ⟨by linarith [hy.1], hy.2⟩
      rw [hd.deriv]
      have hy0 : 0 < y := hy.1
      have hy2 : y < 1 / 2 := hy.2
      have h1y : 0 < 1 - y := by linarith
      -- ψ'(y) = y(1-2y)/(1-y) ≥ 0
      have key : -(1 / (1 - y)) + 1 + 2 * y = y * (1 - 2 * y) / (1 - y) := by
        field_simp
        ring
      rw [key]
      apply div_nonneg _ h1y.le
      have : 0 ≤ 1 - 2 * y := by linarith
      positivity
  have hψ0 : ψ 0 = 0 := by simp [hψ_def]
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_refl _, by norm_num⟩
  have hmemp : p ∈ Icc (0 : ℝ) (1 / 2) := ⟨h0, h2⟩
  have := hmono hmem0 hmemp h0
  rw [hψ0] at this
  simp only [hψ_def] at this
  linarith

/-- Exponentiated form, as used on each light-vertex factor:
`exp (-p - p²) ≤ 1 - p` on `[0, 1/2]`. -/
theorem exp_neg_sub_sq_le_one_sub {p : ℝ} (h0 : 0 ≤ p) (h2 : p ≤ 1 / 2) :
    exp (-p - p ^ 2) ≤ 1 - p := by
  have h1p : (0 : ℝ) < 1 - p := by linarith
  calc exp (-p - p ^ 2) ≤ exp (Real.log (1 - p)) :=
        exp_le_exp.mpr (neg_add_sq_le_log_one_sub h0 h2)
    _ = 1 - p := Real.exp_log h1p

/-- `1 - e^(-ε) ≤ min 1 ε` for `ε ≥ 0` (used to bound the correction
factor `1 - e^(-ε_v)` in Step 2 of Lemma `lemma:whaloweight`). -/
theorem one_sub_exp_neg_le_min {ε : ℝ} (_hε : 0 ≤ ε) :
    1 - exp (-ε) ≤ min 1 ε := by
  apply le_min
  · have : 0 < exp (-ε) := exp_pos _
    linarith
  · have := gfun_nonneg ε
    unfold gfun at this
    linarith

end ChungLuShells
