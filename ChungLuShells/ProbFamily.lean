/-
  Convergence in probability for a family of probability spaces.

  In the Chung-Lu model the probability space `Ω n` changes with `n`, so mathlib's
  `TendstoInMeasure` (one space for all `n`) does not apply. This file defines the
  corresponding notion for a family of spaces, `TendstoInProb μ X c`
  ("`X_n → c` in probability", with `X n : Ω n → ℝ` and `μ n` a measure on `Ω n`), and
  proves the generic lemmas used in the paper:

  * closure: `TendstoInProb.of_event_le` (domination of the deviation events),
    `TendstoInProb.congr_ae`, `TendstoInProb.add`, `TendstoInProb.sub`,
    `TendstoInProb.mul_seq` (scaling by a convergent deterministic sequence),
    `TendstoInProb.add_seq`, `tendstoInProb_det` (deterministic sequences),
    `TendstoInProb.div_of_ratio` (change of normalization);
  * first moment: `tendstoInProb_zero_of_integral_abs` (`E|R_n| = o(c_n) ⇒ R_n/c_n → 0`),
    `tendstoInProb_div_integral_of_lower` (Markov: `X_n ≥ a_n` a.s., `E[X_n]/a_n → 1`
    `⇒ X_n/E[X_n] → 1`, the argument of Theorems `thm:clique-size` and `thm:clique-weight`);
  * second moment: `tendstoInProb_div_integral_of_variance` (Chebyshev:
    `Var(X_n)/E[X_n]² → 0 ⇒ X_n/E[X_n] → 1`);
  * sum of parts: `TendstoInProb.add_one_zero` (a term `→ 1` plus a term `→ 0`).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace ChungLuShells

namespace ProbFamily

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Convergence in probability for a family of probability spaces: `X n : Ω n → ℝ` converges
to the constant `c` in probability (with respect to the measures `μ n`) when, for every
`ε > 0`, `P_n[|X_n - c| ≥ ε] → 0`. This is the meaning of `X_n →^P c` in the paper, where
the probability space of the Chung-Lu graph changes with `n`. -/
def TendstoInProb (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)

variable {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {X Y : ∀ n, Ω n → ℝ} {a b c : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Unfolding of the definition. -/
theorem tendstoInProb_iff :
    TendstoInProb μ X c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) :=
  Iff.rfl

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- To prove convergence in probability it is enough to bound, for every `ε > 0` and `n`
large, the probability of the deviation event by a sequence that tends to zero. -/
theorem tendstoInProb_of_le (B : ℝ → ℕ → ℝ) (hB : ∀ ε : ℝ, 0 < ε → Tendsto (B ε) atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (μ n).real {ω | ε ≤ |X n ω - c|} ≤ B ε n) :
    TendstoInProb μ X c := fun ε hε =>
  squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (h ε hε) (hB ε hε)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Monotonicity of `Measure.real` for almost sure inclusions (finite measures). -/
theorem measureReal_mono_of_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {s t : Set α} (h : ∀ᵐ ω ∂ν, ω ∈ s → ω ∈ t) : ν.real s ≤ ν.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- Domination of deviation events: if for every `ε > 0` there is `δ > 0` such that, for
`n` large, almost surely `|Y_n - b| ≥ ε` implies `|X_n - a| ≥ δ`, then `X_n → a` in
probability implies `Y_n → b` in probability. -/
theorem TendstoInProb.of_event_le (hX : TendstoInProb μ X a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ᵐ ω ∂(μ n), ε ≤ |Y n ω - b| → δ ≤ |X n ω - a|) :
    TendstoInProb μ Y b := by
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := h ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (hX δ hδ)
  filter_upwards [hev] with n hn
  exact measureReal_mono_of_ae hn

/-- Convergence in probability is insensitive to almost sure modifications, for `n` large. -/
theorem TendstoInProb.congr_ae (hX : TendstoInProb μ X c)
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), X n ω = Y n ω) : TendstoInProb μ Y c := by
  refine hX.of_event_le fun ε hε => ⟨ε, hε, ?_⟩
  filter_upwards [h] with n hn
  filter_upwards [hn] with ω hω hY
  rwa [hω]

/-- Pointwise version of `TendstoInProb.congr_ae`. -/
theorem TendstoInProb.congr (hX : TendstoInProb μ X c)
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) : TendstoInProb μ Y c :=
  hX.congr_ae (h.mono fun _ hn => Eventually.of_forall hn)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- A convergent deterministic sequence converges in probability. -/
theorem tendstoInProb_det {d : ℕ → ℝ} {d₀ : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    TendstoInProb μ (fun n _ => d n) d₀ := by
  intro ε hε
  have h0 : Tendsto (fun n => |d n - d₀|) atTop (𝓝 0) := by
    have := (hd.sub_const d₀).abs
    simpa using this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
  have : {ω : Ω n | ε ≤ |d n - d₀|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hn
  rw [this]; simp

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Constants converge in probability. -/
theorem tendstoInProb_const (c : ℝ) : TendstoInProb μ (fun _ _ => c) c :=
  tendstoInProb_det tendsto_const_nhds

/-- Sum of two sequences converging in probability. -/
theorem TendstoInProb.add (hX : TendstoInProb μ X a) (hY : TendstoInProb μ Y b) :
    TendstoInProb μ (fun n ω => X n ω + Y n ω) (a + b) := by
  intro ε hε
  have h2 : 0 < ε / 2 := by positivity
  have hsum := (hX (ε / 2) h2).add (hY (ε / 2) h2)
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => ?_) hsum
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have : |X n ω + Y n ω - (a + b)| ≤ |X n ω - a| + |Y n ω - b| := by
    have := abs_add_le (X n ω - a) (Y n ω - b)
    rwa [show X n ω - a + (Y n ω - b) = X n ω + Y n ω - (a + b) by ring] at this
  linarith [hcon.1, hcon.2]

/-- Scaling by a convergent deterministic sequence: if `X_n → c` in probability and
`d_n → d₀` then `d_n X_n → d₀ c` in probability. -/
theorem TendstoInProb.mul_seq {d : ℕ → ℝ} {d₀ : ℝ} (hX : TendstoInProb μ X c)
    (hd : Tendsto d atTop (𝓝 d₀)) : TendstoInProb μ (fun n ω => d n * X n ω) (d₀ * c) := by
  refine hX.of_event_le fun ε hε => ⟨ε / (2 * (|d₀| + 1)), by positivity, ?_⟩
  have h0 : Tendsto (fun n => |d n - d₀|) atTop (𝓝 0) := by
    have := (hd.sub_const d₀).abs
    simpa using this
  have h1 : Tendsto (fun n => |d n - d₀| * |c|) atTop (𝓝 0) := by
    simpa using h0.mul_const |c|
  filter_upwards [h0.eventually (gt_mem_nhds one_pos),
    h1.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn2
  refine Eventually.of_forall fun ω hω => ?_
  have hpos : 0 < 2 * (|d₀| + 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hdn : |d n| ≤ |d₀| + 1 := by
    have := abs_add_le (d n - d₀) d₀
    rw [sub_add_cancel] at this
    linarith
  have hsplit : |d n * X n ω - d₀ * c| ≤ |d n| * |X n ω - c| + |d n - d₀| * |c| := by
    have := abs_add_le (d n * (X n ω - c)) ((d n - d₀) * c)
    rwa [show d n * (X n ω - c) + (d n - d₀) * c = d n * X n ω - d₀ * c by ring, abs_mul,
      abs_mul] at this
  have hmul : |d n| * |X n ω - c| ≤ (|d₀| + 1) * |X n ω - c| :=
    mul_le_mul_of_nonneg_right hdn (abs_nonneg _)
  nlinarith

/-- Adding a convergent deterministic sequence. -/
theorem TendstoInProb.add_seq {d : ℕ → ℝ} {d₀ : ℝ} (hX : TendstoInProb μ X c)
    (hd : Tendsto d atTop (𝓝 d₀)) : TendstoInProb μ (fun n ω => X n ω + d n) (c + d₀) :=
  hX.add (tendstoInProb_det hd)

/-- Negation. -/
theorem TendstoInProb.neg (hX : TendstoInProb μ X c) :
    TendstoInProb μ (fun n ω => -X n ω) (-c) := by
  have := hX.mul_seq (d := fun _ => -1) (d₀ := -1) tendsto_const_nhds
  simpa using this

/-- Difference of two sequences converging in probability. -/
theorem TendstoInProb.sub (hX : TendstoInProb μ X a) (hY : TendstoInProb μ Y b) :
    TendstoInProb μ (fun n ω => X n ω - Y n ω) (a - b) := by
  have := hX.add hY.neg
  simpa [sub_eq_add_neg] using this

/-- Sum of parts: a term converging to `1` plus a term converging to `0` converges to `1`
in probability. -/
theorem TendstoInProb.add_one_zero (hX : TendstoInProb μ X 1) (hY : TendstoInProb μ Y 0) :
    TendstoInProb μ (fun n ω => X n ω + Y n ω) 1 := by
  have := hX.add hY
  simpa using this

/-- Change of normalization: if `X_n/a_n → 1` in probability and `e_n/a_n → 1`, then
`X_n/e_n → 1` in probability (`a_n ≠ 0` for `n` large). -/
theorem TendstoInProb.div_of_ratio {s e : ℕ → ℝ}
    (hX : TendstoInProb μ (fun n ω => X n ω / s n) 1) (hs : ∀ᶠ n in atTop, s n ≠ 0)
    (he : Tendsto (fun n => e n / s n) atTop (𝓝 1)) :
    TendstoInProb μ (fun n ω => X n ω / e n) 1 := by
  have hinv : Tendsto (fun n => s n / e n) atTop (𝓝 1) := by
    have := he.inv₀ one_ne_zero
    simp only [inv_one] at this
    exact this.congr fun n => by simp [inv_div]
  have := hX.mul_seq hinv
  rw [one_mul] at this
  refine this.congr ?_
  filter_upwards [hs] with n hn ω
  field_simp

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- First-moment method: if `E|R_n| = o(c_n)` (with `c_n > 0` for `n` large) then
`R_n/c_n → 0` in probability. -/
theorem tendstoInProb_zero_of_integral_abs {R : ∀ n, Ω n → ℝ} {s : ℕ → ℝ}
    (hint : ∀ n, Integrable (R n) (μ n)) (hs : ∀ᶠ n in atTop, 0 < s n)
    (h : Tendsto (fun n => (∫ ω, |R n ω| ∂(μ n)) / s n) atTop (𝓝 0)) :
    TendstoInProb μ (fun n ω => R n ω / s n) 0 := by
  refine tendstoInProb_of_le (fun ε n => 1 / ε * ((∫ ω, |R n ω| ∂(μ n)) / s n))
    (fun ε _ => by simpa using h.const_mul (1 / ε)) fun ε hε => ?_
  filter_upwards [hs] with n hn
  have hset : {ω | ε ≤ |R n ω / s n - 0|} = {ω | ε * s n ≤ |R n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, abs_div, abs_of_pos hn, le_div_iff₀ hn]
  rw [hset]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => abs_nonneg (R n ω)) (hint n).abs (ε * s n)
  have hpos : 0 < ε * s n := by positivity
  rw [← le_div_iff₀' hpos] at hmk
  refine hmk.trans (le_of_eq ?_)
  field_simp

/-- Markov-inequality law of large numbers (the argument of Theorems `thm:clique-size` and
`thm:clique-weight`): if `X_n ≥ a_n` almost surely, `a_n > 0` for `n` large and
`E[X_n]/a_n → 1`, then `X_n/E[X_n] → 1` in probability. -/
theorem tendstoInProb_div_integral_of_lower {s : ℕ → ℝ}
    (hint : ∀ n, Integrable (X n) (μ n)) (hlow : ∀ n, ∀ᵐ ω ∂(μ n), s n ≤ X n ω)
    (hpos : ∀ᶠ n in atTop, 0 < s n)
    (hlim : Tendsto (fun n => (∫ ω, X n ω ∂(μ n)) / s n) atTop (𝓝 1)) :
    TendstoInProb μ (fun n ω => X n ω / ∫ ω', X n ω' ∂(μ n)) 1 := by
  have hR : TendstoInProb μ (fun n ω => (X n ω - s n) / s n) 0 := by
    refine tendstoInProb_zero_of_integral_abs (fun n => (hint n).sub (integrable_const _)) hpos ?_
    have h0 : Tendsto (fun n => (∫ ω, X n ω ∂(μ n)) / s n - 1) atTop (𝓝 0) := by
      simpa using hlim.sub_const 1
    refine h0.congr' ?_
    filter_upwards [hpos] with n hn
    have habs : ∫ ω, |X n ω - s n| ∂(μ n) = ∫ ω, (X n ω - s n) ∂(μ n) := by
      refine integral_congr_ae ?_
      filter_upwards [hlow n] with ω hω
      exact abs_of_nonneg (by linarith)
    rw [habs, integral_sub (hint n) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
  have hXs : TendstoInProb μ (fun n ω => X n ω / s n) 1 := by
    have := hR.add_seq (d := fun _ => (1 : ℝ)) tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr ?_
    filter_upwards [hpos] with n hn ω
    field_simp
    ring
  exact hXs.div_of_ratio (hpos.mono fun _ hn => hn.ne') hlim

/-- Chebyshev law of large numbers: if `Var(X_n)/E[X_n]² → 0` (and `E[X_n] ≠ 0` for `n`
large) then `X_n/E[X_n] → 1` in probability. -/
theorem tendstoInProb_div_integral_of_variance (hX : ∀ n, MemLp (X n) 2 (μ n))
    (hE : ∀ᶠ n in atTop, ∫ ω, X n ω ∂(μ n) ≠ 0)
    (h : Tendsto (fun n => variance (X n) (μ n) / (∫ ω, X n ω ∂(μ n)) ^ 2) atTop (𝓝 0)) :
    TendstoInProb μ (fun n ω => X n ω / ∫ ω', X n ω' ∂(μ n)) 1 := by
  refine tendstoInProb_of_le
    (fun ε n => 1 / ε ^ 2 * (variance (X n) (μ n) / (∫ ω, X n ω ∂(μ n)) ^ 2))
    (fun ε _ => by have := h.const_mul (1 / ε ^ 2); rwa [mul_zero] at this) fun ε hε => ?_
  filter_upwards [hE] with n hn
  set m := ∫ ω, X n ω ∂(μ n) with hm
  have hmpos : 0 < |m| := abs_pos.mpr hn
  have hset : {ω | ε ≤ |X n ω / m - 1|} = {ω | ε * |m| ≤ |X n ω - m|} := by
    ext ω
    have : X n ω / m - 1 = (X n ω - m) / m := by field_simp
    simp only [Set.mem_ofPred_eq, this, abs_div, le_div_iff₀ hmpos]
  rw [hset]
  have hc : 0 < ε * |m| := by positivity
  have hch := meas_ge_le_variance_div_sq (hX n) hc
  refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) hch).trans (le_of_eq ?_)
  rw [mul_pow, sq_abs]
  field_simp

/-- Second-moment method for a remainder: if `E[R_n²] = o(c_n²)` (with `c_n > 0` for `n`
large) then `R_n/c_n → 0` in probability. This follows from the first-moment method and the
Cauchy-Schwarz inequality `E|R_n| ≤ √E[R_n²]`. -/
theorem tendstoInProb_zero_of_integral_sq {R : ∀ n, Ω n → ℝ} {s : ℕ → ℝ}
    (hR : ∀ n, MemLp (R n) 2 (μ n)) (hs : ∀ᶠ n in atTop, 0 < s n)
    (h : Tendsto (fun n => (∫ ω, (R n ω) ^ 2 ∂(μ n)) / s n ^ 2) atTop (𝓝 0)) :
    TendstoInProb μ (fun n ω => R n ω / s n) 0 := by
  refine tendstoInProb_of_le (fun ε n => 1 / ε ^ 2 * ((∫ ω, (R n ω) ^ 2 ∂(μ n)) / s n ^ 2))
    (fun ε _ => by have := h.const_mul (1 / ε ^ 2); rwa [mul_zero] at this) fun ε hε => ?_
  filter_upwards [hs] with n hn
  have hset : {ω | ε ≤ |R n ω / s n - 0|} ⊆ {ω | (ε * s n) ^ 2 ≤ (R n ω) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, abs_div, abs_of_pos hn, le_div_iff₀ hn] at hω
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (R n ω)]
    exact pow_le_pow_left₀ (by positivity) hω 2
  refine (measureReal_mono hset).trans ?_
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (R n ω)) (hR n).integrable_sq ((ε * s n) ^ 2)
  have hpos : 0 < (ε * s n) ^ 2 := by positivity
  rw [← le_div_iff₀' hpos] at hmk
  refine hmk.trans (le_of_eq ?_)
  field_simp

end ProbFamily

end ChungLuShells
