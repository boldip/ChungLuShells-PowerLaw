/-
  The multiplicative Chernoff bound of the paper (equation `eqn:chernoff`).

  If `Z = ∑ i ∈ s, Y i` is a finite sum of independent random variables
  with `0 ≤ Y i ≤ b` (almost surely) and `M = E[Z]`, then for every
  `0 < ε ≤ 1`

      P[ |Z - M| ≥ ε M ] ≤ 2 exp(-ε² M / (3 b)).

  This file is generic: it does not depend on the Chung-Lu model. The
  sample space `Ω` is an arbitrary measurable space and the law `μ` an
  arbitrary measure; that `μ` is a probability measure is a consequence
  of the independence hypothesis (`iIndepFun.isProbabilityMeasure`), so
  the results apply verbatim to a conditional measure
  `ProbabilityTheory.cond μ A` (see `chernoff_cond`).

  Proof (the standard one). By convexity of `exp`, a variable `X` with
  values in `[0, b]` satisfies
  `E[exp (t X)] ≤ 1 + (exp (t b) - 1) E[X] / b ≤ exp ((exp (t b) - 1) E[X] / b)`
  for every real `t` (`mgf_le_exp_of_bounded`); by independence
  `E[exp (t Z)] ≤ exp ((exp (t b) - 1) M / b)` (`mgf_sum_le_exp`). Markov's
  inequality (mathlib's `measure_ge_le_exp_mul_mgf` and
  `measure_le_le_exp_mul_mgf`) with `t = log (1 + ε) / b` gives the upper
  tail, and with `t = log (1 - ε) / b` the lower tail (`t = -log 2 / b`
  when `ε = 1`); the exponents are estimated by the elementary
  inequalities `ε² / 3 ≤ (1 + ε) log (1 + ε) - ε` on `[0, 1]` and
  `ε² / 2 ≤ (1 - ε) log (1 - ε) + ε` on `[0, 1)`.

  Main statements:
  * `chernoff_upper`     : `P[(1 + ε) M ≤ Z] ≤ exp (-ε² M / (3 b))`;
  * `chernoff_lower`     : `P[Z ≤ (1 - ε) M] ≤ exp (-ε² M / (2 b))`;
  * `chernoff`           : `P[ε M ≤ |Z - M|] ≤ 2 exp (-ε² M / (3 b))`
                           (equation `eqn:chernoff`);
  * `chernoff_strict`    : the same for `ε M < |Z - M|`;
  * `chernoff_cond`, `chernoff_cond_strict` : the same under `μ[|A]`;
  * `chernoff_indicator_upper`, `chernoff_indicator_lower`,
    `chernoff_indicator`, `chernoff_indicator_strict` : the case
    `Y i = c i · 1[E i]` of a weighted sum of independent indicators.

  No hypothesis excludes `M = 0`: in that case the bounds hold trivially
  (their right-hand sides are `1` and `2`).
-/
import Mathlib

open Real MeasureTheory ProbabilityTheory Finset

namespace ChungLuShells

namespace Chernoff

/-! ## Elementary inequalities -/

/-- The exponent estimate of the upper tail of `eqn:chernoff`:
`ε² / 3 ≤ (1 + ε) log (1 + ε) - ε` for `0 ≤ ε ≤ 1`. -/
lemma sq_div_three_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ (1 + ε) * log (1 + ε) - ε := by
  have h := le_log_one_add_of_nonneg h0
  have h2 : (1 + ε) * (2 * ε / (ε + 2)) ≤ (1 + ε) * log (1 + ε) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have e : (1 + ε) * (2 * ε / (ε + 2)) - ε = ε ^ 2 / (ε + 2) := by
    field_simp
    ring
  have h3 : ε ^ 2 / 3 ≤ ε ^ 2 / (ε + 2) :=
    div_le_div_of_nonneg_left (sq_nonneg ε) (by linarith) (by linarith)
  linarith

/-- The exponent estimate of the lower tail of `eqn:chernoff`:
`ε² / 2 ≤ (1 - ε) log (1 - ε) + ε` for `0 ≤ ε < 1`. -/
lemma sq_div_two_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    ε ^ 2 / 2 ≤ (1 - ε) * log (1 - ε) + ε := by
  let g : ℝ → ℝ := fun x => (1 - x) * log (1 - x) + x - x ^ 2 / 2
  have hd : ∀ x : ℝ, x < 1 → HasDerivAt g (-log (1 - x) - x) x := by
    intro x hx
    have hx' : (1 - x) ≠ 0 := by linarith
    have d1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have d2 := d1.log hx'
    have d3 := ((d1.mul d2).add (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).div_const 2)
    have e1 : (1 - x) * (-1 / (1 - x)) = -1 := by
      field_simp
    have e2 : (2 : ℕ) - 1 = 1 := rfl
    convert d3 using 1
    · rfl
    · rw [e1, e2]
      push_cast
      ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun x hx => (hd x hx.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun x hx => (hd x hx.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hd x hx.2).deriv]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith [hx.2])
      linarith
  have h := hmono (Set.left_mem_Ico.2 one_pos) ⟨h0, h1⟩ h0
  simp only [g] at h
  norm_num at h
  linarith

/-- Convexity of the exponential on `[0, b]`: the graph of `x ↦ exp (t x)` lies
below the chord through `(0, 1)` and `(b, exp (t b))`. -/
lemma exp_mul_le_chord {b : ℝ} (hb : 0 < b) (t : ℝ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ b) :
    exp (t * x) ≤ 1 + x / b * (exp (t * b) - 1) := by
  have hxb : x / b ≤ 1 := (div_le_one hb).2 hx
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * b))
    (show (0 : ℝ) ≤ 1 - x / b by linarith) (div_nonneg h0 hb.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  have e : x / b * (t * b) = t * x := by
    field_simp
  rw [e] at h
  linarith

/-! ## Moment generating functions -/

section MGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A random variable that is almost surely in `[0, c]` is integrable. -/
lemma integrable_of_bounded [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ}
    (hX : AEMeasurable X μ) (hbd : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ c) : Integrable X μ := by
  refine Integrable.of_bound hX.aestronglyMeasurable c ?_
  filter_upwards [hbd] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

/-- If `X` is almost surely in `[0, c]`, then `exp (t X)` is integrable for every `t`. -/
lemma integrable_exp_mul_of_bounded [IsFiniteMeasure μ] {X : Ω → ℝ} {c : ℝ}
    (hX : AEMeasurable X μ) (hbd : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ c) (t : ℝ) :
    Integrable (fun ω => exp (t * X ω)) μ := by
  refine Integrable.of_bound (hX.const_mul t).exp.aestronglyMeasurable (exp (|t| * c)) ?_
  filter_upwards [hbd] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (exp_pos _).le, exp_le_exp]
  calc t * X ω ≤ |t| * X ω := mul_le_mul_of_nonneg_right (le_abs_self t) hω.1
    _ ≤ |t| * c := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg t)

/-- First step of the proof of `eqn:chernoff`: for a random variable `X` with values in
`[0, b]` and every real `t`, `E[exp (t X)] ≤ exp ((exp (t b) - 1) E[X] / b)`. -/
lemma mgf_le_exp_of_bounded [IsProbabilityMeasure μ] {X : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hX : AEMeasurable X μ) (hbd : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ b) (t : ℝ) :
    mgf X μ t ≤ exp ((exp (t * b) - 1) * (∫ ω, X ω ∂μ) / b) := by
  have hint : Integrable X μ := integrable_of_bounded hX hbd
  have hint' : Integrable (fun ω => 1 + X ω / b * (exp (t * b) - 1)) μ :=
    (integrable_const _).add ((hint.div_const b).mul_const _)
  have h1 : mgf X μ t ≤ ∫ ω, (1 + X ω / b * (exp (t * b) - 1)) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => (exp_pos _).le) hint' ?_
    filter_upwards [hbd] with ω hω
    exact exp_mul_le_chord hb t hω.1 hω.2
  have h2 : ∫ ω, (1 + X ω / b * (exp (t * b) - 1)) ∂μ
      = 1 + (∫ ω, X ω ∂μ) / b * (exp (t * b) - 1) := by
    rw [integral_add (integrable_const _) ((hint.div_const b).mul_const _),
      integral_mul_const, integral_div]
    simp
  have h3 := add_one_le_exp ((exp (t * b) - 1) * (∫ ω, X ω ∂μ) / b)
  have e : (exp (t * b) - 1) * (∫ ω, X ω ∂μ) / b
      = (∫ ω, X ω ∂μ) / b * (exp (t * b) - 1) := by ring
  linarith

variable {ι : Type*} {Y : ι → Ω → ℝ} {s : Finset ι} {b : ℝ}

/-- The sum of variables almost surely in `[0, b]` is almost surely in `[0, |s| b]`. -/
lemma ae_sum_bounded (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) :
    ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, Y i ω ∧ ∑ i ∈ s, Y i ω ≤ s.card * b := by
  have h : ∀ᵐ ω ∂μ, ∀ i ∈ s, 0 ≤ Y i ω ∧ Y i ω ≤ b :=
    (ae_ball_iff s.countable_toSet).2 hbd
  filter_upwards [h] with ω hω
  refine ⟨Finset.sum_nonneg fun i hi => (hω i hi).1, ?_⟩
  calc ∑ i ∈ s, Y i ω ≤ ∑ _i ∈ s, b := Finset.sum_le_sum fun i hi => (hω i hi).2
    _ = s.card * b := by simp

/-- Linearity of the expectation for the sum `Z`: `E[Z] = ∑ i ∈ s, E[Y i]`. -/
lemma integral_sum_eq [IsFiniteMeasure μ] (hm : ∀ i, AEMeasurable (Y i) μ)
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) :
    ∫ ω, ∑ i ∈ s, Y i ω ∂μ = ∑ i ∈ s, ∫ ω, Y i ω ∂μ :=
  integral_finsetSum s fun i hi => integrable_of_bounded (hm i) (hbd i hi)

/-- Second step of the proof of `eqn:chernoff`: for a sum `Z` of independent random variables
with values in `[0, b]` and every real `t`, `E[exp (t Z)] ≤ exp ((exp (t b) - 1) E[Z] / b)`. -/
lemma mgf_sum_le_exp (hb : 0 < b) (hind : iIndepFun Y μ) (hm : ∀ i, AEMeasurable (Y i) μ)
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) (t : ℝ) :
    mgf (fun ω => ∑ i ∈ s, Y i ω) μ t
      ≤ exp ((exp (t * b) - 1) * (∫ ω, ∑ i ∈ s, Y i ω ∂μ) / b) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have e : (fun ω => ∑ i ∈ s, Y i ω) = ∑ i ∈ s, Y i := by
    funext ω
    simp
  rw [integral_sum_eq hm hbd, e, hind.mgf_sum₀ hm s, Finset.mul_sum, Finset.sum_div, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg)
    fun i hi => mgf_le_exp_of_bounded hb (hm i) (hbd i hi) t

end MGF

/-! ## The Chernoff bound -/

section Main

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ι : Type*} {Y : ι → Ω → ℝ} {s : Finset ι} {b ε : ℝ}

/-- The expectation of a sum of almost surely nonnegative variables is nonnegative. -/
lemma integral_sum_nonneg (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) :
    0 ≤ ∫ ω, ∑ i ∈ s, Y i ω ∂μ :=
  integral_nonneg_of_ae ((ae_sum_bounded hbd).mono fun _ h => h.1)

/-- Upper tail of the multiplicative Chernoff bound `eqn:chernoff`: if `Z = ∑ i ∈ s, Y i` is a
sum of independent random variables with values in `[0, b]` and `M = E[Z]`, then for
`0 ≤ ε ≤ 1` we have `P[Z ≥ (1 + ε) M] ≤ exp (-ε² M / (3 b))`. -/
theorem chernoff_upper (hb : 0 < b) (hind : iIndepFun Y μ) (hm : ∀ i, AEMeasurable (Y i) μ)
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | (1 + ε) * (∫ ω, ∑ i ∈ s, Y i ω ∂μ) ≤ ∑ i ∈ s, Y i ω}
      ≤ exp (-(ε ^ 2 * (∫ ω, ∑ i ∈ s, Y i ω ∂μ)) / (3 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  set M := ∫ ω, ∑ i ∈ s, Y i ω ∂μ with hM
  have hM0 : 0 ≤ M := integral_sum_nonneg hbd
  have hZm : AEMeasurable (fun ω => ∑ i ∈ s, Y i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i _ => hm i
  have hpos : 0 < 1 + ε := by linarith
  set t := log (1 + ε) / b with ht
  have ht0 : 0 ≤ t := div_nonneg (log_nonneg (by linarith)) hb.le
  have htb : exp (t * b) = 1 + ε := by
    rw [ht, div_mul_cancel₀ _ hb.ne', exp_log hpos]
  have h1 := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i ∈ s, Y i ω)
    ((1 + ε) * M) ht0 (integrable_exp_mul_of_bounded hZm (ae_sum_bounded hbd) t)
  have h2 := mgf_sum_le_exp hb hind hm hbd t
  rw [htb, ← hM] at h2
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have key := sq_div_three_le hε0 hε1
  have hq : 0 ≤ M / b := div_nonneg hM0 hb.le
  have e1 : -t * ((1 + ε) * M) + (1 + ε - 1) * M / b
      = -(M / b * ((1 + ε) * log (1 + ε) - ε)) := by
    rw [ht]
    field_simp
    ring
  have e2 : -(ε ^ 2 * M) / (3 * b) = -(M / b * (ε ^ 2 / 3)) := by
    field_simp
  rw [e1, e2]
  exact neg_le_neg (mul_le_mul_of_nonneg_left key hq)

/-- Lower tail of the multiplicative Chernoff bound `eqn:chernoff`: if `Z = ∑ i ∈ s, Y i` is a
sum of independent random variables with values in `[0, b]` and `M = E[Z]`, then for
`0 ≤ ε ≤ 1` we have `P[Z ≤ (1 - ε) M] ≤ exp (-ε² M / (2 b))`. -/
theorem chernoff_lower (hb : 0 < b) (hind : iIndepFun Y μ) (hm : ∀ i, AEMeasurable (Y i) μ)
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ∑ i ∈ s, Y i ω ≤ (1 - ε) * (∫ ω, ∑ i ∈ s, Y i ω ∂μ)}
      ≤ exp (-(ε ^ 2 * (∫ ω, ∑ i ∈ s, Y i ω ∂μ)) / (2 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  set M := ∫ ω, ∑ i ∈ s, Y i ω ∂μ with hM
  have hM0 : 0 ≤ M := integral_sum_nonneg hbd
  have hZm : AEMeasurable (fun ω => ∑ i ∈ s, Y i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i _ => hm i
  have hq : 0 ≤ M / b := div_nonneg hM0 hb.le
  -- the generic Markov step, for an arbitrary `t ≤ 0`
  have markov : ∀ t : ℝ, t ≤ 0 →
      μ.real {ω | ∑ i ∈ s, Y i ω ≤ (1 - ε) * M}
        ≤ exp (-t * ((1 - ε) * M) + (exp (t * b) - 1) * M / b) := by
    intro t ht0
    have h1 := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i ∈ s, Y i ω)
      ((1 - ε) * M) ht0 (integrable_exp_mul_of_bounded hZm (ae_sum_bounded hbd) t)
    have h2 := mgf_sum_le_exp hb hind hm hbd t
    rw [← hM] at h2
    rw [exp_add]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
  rcases hε1.lt_or_eq with hlt | heq
  · -- `ε < 1`: take `t = log (1 - ε) / b`
    have hpos : 0 < 1 - ε := by linarith
    set t := log (1 - ε) / b with ht
    have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (log_nonpos hpos.le (by linarith)) hb.le
    have htb : exp (t * b) = 1 - ε := by
      rw [ht, div_mul_cancel₀ _ hb.ne', exp_log hpos]
    refine (markov t ht0).trans ?_
    rw [htb, exp_le_exp]
    have key := sq_div_two_le hε0 hlt
    have e1 : -t * ((1 - ε) * M) + (1 - ε - 1) * M / b
        = -(M / b * ((1 - ε) * log (1 - ε) + ε)) := by
      rw [ht]
      field_simp
      ring
    have e2 : -(ε ^ 2 * M) / (2 * b) = -(M / b * (ε ^ 2 / 2)) := by
      field_simp
    rw [e1, e2]
    exact neg_le_neg (mul_le_mul_of_nonneg_left key hq)
  · -- `ε = 1`: take `t = -log 2 / b`, so that `exp (t b) = 1 / 2`
    set t := -log 2 / b with ht
    have ht0 : t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (log_nonneg one_le_two)) hb.le
    have htb : exp (t * b) = 1 / 2 := by
      rw [ht, div_mul_cancel₀ _ hb.ne', exp_neg, exp_log two_pos, one_div]
    refine (markov t ht0).trans ?_
    rw [htb, exp_le_exp, heq]
    have e1 : -t * ((1 - 1) * M) + (1 / 2 - 1) * M / b = -(M / b * (1 / 2)) := by
      ring
    have e2 : -((1 : ℝ) ^ 2 * M) / (2 * b) = -(M / b * (1 / 2)) := by
      field_simp
    rw [e1, e2]

/-- **Multiplicative Chernoff bound**, equation `eqn:chernoff` of the paper: if
`Z = ∑ i ∈ s, Y i` is a finite sum of independent random variables with `0 ≤ Y i ≤ b`
(almost surely) and `M = E[Z]`, then for every `0 ≤ ε ≤ 1`
`P[|Z - M| ≥ ε M] ≤ 2 exp (-ε² M / (3 b))`.

The measure `μ` is arbitrary: it is a probability measure because of `hind`. The case
`M = 0` is included (the right-hand side is then `2`). -/
theorem chernoff (hb : 0 < b) (hind : iIndepFun Y μ) (hm : ∀ i, AEMeasurable (Y i) μ)
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ε * (∫ ω, ∑ i ∈ s, Y i ω ∂μ) ≤ |∑ i ∈ s, Y i ω - ∫ ω, ∑ i ∈ s, Y i ω ∂μ|}
      ≤ 2 * exp (-(ε ^ 2 * (∫ ω, ∑ i ∈ s, Y i ω ∂μ)) / (3 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hu := chernoff_upper hb hind hm hbd hε0 hε1
  have hl := chernoff_lower hb hind hm hbd hε0 hε1
  set M := ∫ ω, ∑ i ∈ s, Y i ω ∂μ with hM
  have hM0 : 0 ≤ M := integral_sum_nonneg hbd
  have hsub : {ω | ε * M ≤ |∑ i ∈ s, Y i ω - M|}
      ⊆ {ω | (1 + ε) * M ≤ ∑ i ∈ s, Y i ω} ∪ {ω | ∑ i ∈ s, Y i ω ≤ (1 - ε) * M} := by
    intro ω hω
    rcases le_abs.1 (show ε * M ≤ |∑ i ∈ s, Y i ω - M| from hω) with h | h
    · left
      show (1 + ε) * M ≤ ∑ i ∈ s, Y i ω
      linarith
    · right
      show ∑ i ∈ s, Y i ω ≤ (1 - ε) * M
      linarith
  have h23 : exp (-(ε ^ 2 * M) / (2 * b)) ≤ exp (-(ε ^ 2 * M) / (3 * b)) := by
    rw [exp_le_exp]
    have hq : 0 ≤ ε ^ 2 * M / b := div_nonneg (mul_nonneg (sq_nonneg ε) hM0) hb.le
    have e2 : -(ε ^ 2 * M) / (2 * b) = -(ε ^ 2 * M / b) / 2 := by
      field_simp
    have e3 : -(ε ^ 2 * M) / (3 * b) = -(ε ^ 2 * M / b) / 3 := by
      field_simp
    rw [e2, e3]
    linarith
  calc μ.real {ω | ε * M ≤ |∑ i ∈ s, Y i ω - M|}
      ≤ μ.real ({ω | (1 + ε) * M ≤ ∑ i ∈ s, Y i ω} ∪ {ω | ∑ i ∈ s, Y i ω ≤ (1 - ε) * M}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | (1 + ε) * M ≤ ∑ i ∈ s, Y i ω}
        + μ.real {ω | ∑ i ∈ s, Y i ω ≤ (1 - ε) * M} := measureReal_union_le _ _
    _ ≤ 2 * exp (-(ε ^ 2 * M) / (3 * b)) := by linarith

/-- The multiplicative Chernoff bound `eqn:chernoff` with a strict inequality in the event,
as used in the paper: `P[|Z - M| > ε M] ≤ 2 exp (-ε² M / (3 b))`. -/
theorem chernoff_strict (hb : 0 < b) (hind : iIndepFun Y μ) (hm : ∀ i, AEMeasurable (Y i) μ)
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ε * (∫ ω, ∑ i ∈ s, Y i ω ∂μ) < |∑ i ∈ s, Y i ω - ∫ ω, ∑ i ∈ s, Y i ω ∂μ|}
      ≤ 2 * exp (-(ε ^ 2 * (∫ ω, ∑ i ∈ s, Y i ω ∂μ)) / (3 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  refine (measureReal_mono ?_).trans (chernoff hb hind hm hbd hε0 hε1)
  intro ω hω
  exact le_of_lt (show ε * (∫ ω, ∑ i ∈ s, Y i ω ∂μ)
    < |∑ i ∈ s, Y i ω - ∫ ω, ∑ i ∈ s, Y i ω ∂μ| from hω)

/-! ## Conditional form -/

/-- The multiplicative Chernoff bound `eqn:chernoff` applied conditionally: the variables
`Y i` are independent and bounded under the conditional measure `μ[|A]`, and `M` is the
conditional expectation `E[Z | A]` (the integral with respect to `μ[|A]`). No assumption on
`A` or `μ` is needed: the independence hypothesis already forces `μ[|A]` to be a probability
measure (for a finite `μ`, this means `μ A ≠ 0`). -/
theorem chernoff_cond {A : Set Ω} (hb : 0 < b) (hind : iIndepFun Y μ[|A])
    (hm : ∀ i, AEMeasurable (Y i) μ[|A])
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ[|A], 0 ≤ Y i ω ∧ Y i ω ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ[|A].real {ω | ε * (∫ ω, ∑ i ∈ s, Y i ω ∂μ[|A])
        ≤ |∑ i ∈ s, Y i ω - ∫ ω, ∑ i ∈ s, Y i ω ∂μ[|A]|}
      ≤ 2 * exp (-(ε ^ 2 * (∫ ω, ∑ i ∈ s, Y i ω ∂μ[|A])) / (3 * b)) :=
  chernoff hb hind hm hbd hε0 hε1

/-- The conditional form of `eqn:chernoff` with a strict inequality in the event. -/
theorem chernoff_cond_strict {A : Set Ω} (hb : 0 < b) (hind : iIndepFun Y μ[|A])
    (hm : ∀ i, AEMeasurable (Y i) μ[|A])
    (hbd : ∀ i ∈ s, ∀ᵐ ω ∂μ[|A], 0 ≤ Y i ω ∧ Y i ω ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ[|A].real {ω | ε * (∫ ω, ∑ i ∈ s, Y i ω ∂μ[|A])
        < |∑ i ∈ s, Y i ω - ∫ ω, ∑ i ∈ s, Y i ω ∂μ[|A]|}
      ≤ 2 * exp (-(ε ^ 2 * (∫ ω, ∑ i ∈ s, Y i ω ∂μ[|A])) / (3 * b)) :=
  chernoff_strict hb hind hm hbd hε0 hε1

end Main

/-! ## Weighted sums of independent indicators -/

section Indicator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ι : Type*} {E : ι → Set Ω} {c : ι → ℝ} {s : Finset ι} {b ε : ℝ}

/-- The weighted indicators `c i · 1[E i]` of independent events are independent. -/
lemma iIndepFun_weighted_indicator (hind : iIndepSet E μ) :
    iIndepFun (fun i => (E i).indicator fun _ => c i) μ := by
  have h := (hind.iIndepFun_indicator (β := ℝ)).comp (fun i (x : ℝ) => c i * x)
    (fun i => measurable_const_mul (c i))
  convert h using 2 with i
  funext ω
  by_cases hω : ω ∈ E i <;> simp [Set.indicator, hω]

/-- The expectation of a weighted sum of indicators: `E[∑ c i · 1[E i]] = ∑ c i · P[E i]`. -/
lemma integral_weighted_indicator [IsFiniteMeasure μ] (hE : ∀ i, MeasurableSet (E i)) :
    ∫ ω, ∑ i ∈ s, (E i).indicator (fun _ => c i) ω ∂μ = ∑ i ∈ s, c i * μ.real (E i) := by
  rw [integral_finsetSum s fun i _ => (integrable_const (c i)).indicator (hE i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const (c i) (hE i), smul_eq_mul, mul_comm]

/-- A weighted indicator with weight in `[0, b]` takes values in `[0, b]`. -/
lemma weighted_indicator_bounded (hb : 0 < b) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ b) :
    ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ (E i).indicator (fun _ => c i) ω
      ∧ (E i).indicator (fun _ => c i) ω ≤ b := by
  intro i hi
  refine ae_of_all _ fun ω => ?_
  by_cases hω : ω ∈ E i
  · simpa [Set.indicator, hω] using hc i hi
  · simpa [Set.indicator, hω] using hb.le

/-- Upper tail of `eqn:chernoff` for a weighted sum of independent indicators
`Z = ∑ i ∈ s, c i · 1[E i]` with `0 ≤ c i ≤ b` and `M = ∑ i ∈ s, c i · P[E i]`:
`P[Z ≥ (1 + ε) M] ≤ exp (-ε² M / (3 b))`. -/
theorem chernoff_indicator_upper (hb : 0 < b) (hind : iIndepSet E μ)
    (hE : ∀ i, MeasurableSet (E i)) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | (1 + ε) * (∑ i ∈ s, c i * μ.real (E i))
        ≤ ∑ i ∈ s, (E i).indicator (fun _ => c i) ω}
      ≤ exp (-(ε ^ 2 * (∑ i ∈ s, c i * μ.real (E i))) / (3 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h := chernoff_upper (s := s) hb (iIndepFun_weighted_indicator (c := c) hind)
    (fun i => (measurable_const.indicator (hE i)).aemeasurable)
    (weighted_indicator_bounded hb hc) hε0 hε1
  rwa [integral_weighted_indicator hE] at h

/-- Lower tail of `eqn:chernoff` for a weighted sum of independent indicators
`Z = ∑ i ∈ s, c i · 1[E i]` with `0 ≤ c i ≤ b` and `M = ∑ i ∈ s, c i · P[E i]`:
`P[Z ≤ (1 - ε) M] ≤ exp (-ε² M / (2 b))`. -/
theorem chernoff_indicator_lower (hb : 0 < b) (hind : iIndepSet E μ)
    (hE : ∀ i, MeasurableSet (E i)) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ∑ i ∈ s, (E i).indicator (fun _ => c i) ω
        ≤ (1 - ε) * (∑ i ∈ s, c i * μ.real (E i))}
      ≤ exp (-(ε ^ 2 * (∑ i ∈ s, c i * μ.real (E i))) / (2 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h := chernoff_lower (s := s) hb (iIndepFun_weighted_indicator (c := c) hind)
    (fun i => (measurable_const.indicator (hE i)).aemeasurable)
    (weighted_indicator_bounded hb hc) hε0 hε1
  rwa [integral_weighted_indicator hE] at h

/-- The multiplicative Chernoff bound `eqn:chernoff` for a weighted sum of independent
indicators: if the events `E i` are independent, `0 ≤ c i ≤ b`,
`Z = ∑ i ∈ s, c i · 1[E i]` and `M = E[Z] = ∑ i ∈ s, c i · P[E i]`, then for `0 ≤ ε ≤ 1`
`P[|Z - M| ≥ ε M] ≤ 2 exp (-ε² M / (3 b))`. This is the form used in the paper
(`W_{k+1}` with `b = w_max`, and `|V(k+1)|` with `c i = 1`, `b = 1`). The measure `μ` is
arbitrary (it is a probability measure because of `hind`), so the statement applies to a
conditional measure `μ[|A]`. -/
theorem chernoff_indicator (hb : 0 < b) (hind : iIndepSet E μ)
    (hE : ∀ i, MeasurableSet (E i)) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ε * (∑ i ∈ s, c i * μ.real (E i))
        ≤ |∑ i ∈ s, (E i).indicator (fun _ => c i) ω - ∑ i ∈ s, c i * μ.real (E i)|}
      ≤ 2 * exp (-(ε ^ 2 * (∑ i ∈ s, c i * μ.real (E i))) / (3 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h := chernoff (s := s) hb (iIndepFun_weighted_indicator (c := c) hind)
    (fun i => (measurable_const.indicator (hE i)).aemeasurable)
    (weighted_indicator_bounded hb hc) hε0 hε1
  rwa [integral_weighted_indicator hE] at h

/-- The bound `chernoff_indicator` (equation `eqn:chernoff` for a weighted sum of independent
indicators) with a strict inequality in the event. -/
theorem chernoff_indicator_strict (hb : 0 < b) (hind : iIndepSet E μ)
    (hE : ∀ i, MeasurableSet (E i)) (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ b)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ε * (∑ i ∈ s, c i * μ.real (E i))
        < |∑ i ∈ s, (E i).indicator (fun _ => c i) ω - ∑ i ∈ s, c i * μ.real (E i)|}
      ≤ 2 * exp (-(ε ^ 2 * (∑ i ∈ s, c i * μ.real (E i))) / (3 * b)) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  refine (measureReal_mono ?_).trans (chernoff_indicator hb hind hE hc hε0 hε1)
  intro ω hω
  exact le_of_lt (show ε * (∑ i ∈ s, c i * μ.real (E i))
    < |∑ i ∈ s, (E i).indicator (fun _ => c i) ω - ∑ i ∈ s, c i * μ.real (E i)| from hω)

end Indicator

end Chernoff

end ChungLuShells
