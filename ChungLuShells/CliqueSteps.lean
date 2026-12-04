/-
  Elementary (deterministic) steps of the clique section and of its
  appendix proofs:

  * proof of Theorem `thm:clique-size` (Appendix): the rewriting
    `eq:pij` of `p_{ij}` in terms of `x_n`; the bound on `ij`; the
    bound `ij/x_n² ≥ 1 + t/(16 i_max)` with its two helper facts;
    `log(1+u) ≥ u/2`; the product bound on `q_{i_max+t}`; the Gaussian
    sum-to-integral bound of the third term; monotonicity of `p_{ij}`
    and `q_i` in `i` (fourth term);
  * proof of Theorem `thm:clique-weight`: the bound `Σ_{d∈D} w_d ≤ √S |D|`
    and the exponent arithmetic;
  * proof of Lemma `lemma:W` and inequality `eqn:S-sharp`: sum versus
    integral for `t^(-ρ)`, the two-sided bound on `S`, and the exponent
    facts stated after `eqn:S-sharp`;
  * Corollary `cor:certified-halo-weight` (closed form exponent);
  * the role of `h_n` (Section `sec:halocentralclique`);
  * Remark `rem:whaloweight-hyp`.

  Probabilistic statements (independence of edges, expectations,
  asymptotics) stay on paper.
-/
import Mathlib

open Real MeasureTheory Set Finset

namespace ChungLuShells

namespace CliqueSteps

/-! ### Proof of Theorem `thm:clique-size` -/

/-- Proof of Theorem `thm:clique-size`, equation `eq:pij`: with
`ρ = 1/(γ-1)` and `x_n = n S^(-(γ-1)/2)`,
`w_i w_j / S = (n/i)^ρ (n/j)^ρ / S = (x_n²/(ij))^ρ`. -/
theorem pij_rewrite {n S i j γ : ℝ} (hn : 0 < n) (hS : 0 < S) (hi : 0 < i) (hj : 0 < j)
    (hγ : 1 < γ) :
    (n / i) ^ (1 / (γ - 1)) * (n / j) ^ (1 / (γ - 1)) / S =
      ((n * S ^ (-(γ - 1) / 2)) ^ 2 / (i * j)) ^ (1 / (γ - 1)) := by
  have hg : γ - 1 ≠ 0 := by linarith
  have hx2 : (n * S ^ (-(γ - 1) / 2)) ^ 2 = n ^ 2 * S ^ (-(γ - 1)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
    congr 2
    push_cast
    ring
  rw [hx2]
  have h1 : n ^ 2 * S ^ (-(γ - 1)) / (i * j) = ((n / i) * (n / j)) * S ^ (-(γ - 1)) := by
    field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hS.le]
  have h2 : -(γ - 1) * (1 / (γ - 1)) = -1 := by field_simp
  rw [h2, Real.rpow_neg_one]
  field_simp

/-- Proof of Theorem `thm:clique-size`, bound on `ij`: for
`j ≥ i_max - t/4` and `i = i_max + t` with `0 ≤ t ≤ i_max`,
`ij ≥ (i_max+t)(i_max-t/4) = i_max² + 3 i_max t/4 - t²/4 ≥ i_max² + i_max t/2`. -/
theorem ij_lower {imax t i j : ℝ} (h1 : 1 ≤ imax) (ht0 : 0 ≤ t) (hti : t ≤ imax)
    (hj : imax - t / 4 ≤ j) (hi : i = imax + t) :
    imax ^ 2 + imax * t / 2 ≤ i * j := by
  subst hi
  have hchain : (imax + t) * (imax - t / 4) = imax ^ 2 + 3 * imax * t / 4 - t ^ 2 / 4 := by
    ring
  have h2 : imax ^ 2 + imax * t / 2 ≤ imax ^ 2 + 3 * imax * t / 4 - t ^ 2 / 4 := by
    nlinarith
  have h3 : (imax + t) * (imax - t / 4) ≤ (imax + t) * j :=
    mul_le_mul_of_nonneg_left hj (by linarith)
  linarith

/-- Proof of Theorem `thm:clique-size`, first helper fact:
`i_max t/2 - 2 i_max - 1 ≥ i_max t/8` for `t ≥ 6`, `i_max ≥ 4`. -/
theorem helper_linear {imax t : ℝ} (hi : 4 ≤ imax) (ht : 6 ≤ t) :
    imax * t / 8 ≤ imax * t / 2 - 2 * imax - 1 := by
  nlinarith

/-- Proof of Theorem `thm:clique-size`, second helper fact:
`(i_max+1)² ≤ 2 i_max²` for `i_max ≥ 3`. -/
theorem helper_sq {imax : ℝ} (hi : 3 ≤ imax) : (imax + 1) ^ 2 ≤ 2 * imax ^ 2 := by
  nlinarith

/-- Proof of Theorem `thm:clique-size`:
`(i_max² + i_max t/2)/(i_max+1)² ≥ 1 + t/(16 i_max)` for `i_max ≥ 4`, `t ≥ 6`. -/
theorem ratio_lower {imax t : ℝ} (hi : 4 ≤ imax) (ht : 6 ≤ t) :
    1 + t / (16 * imax) ≤ (imax ^ 2 + imax * t / 2) / (imax + 1) ^ 2 := by
  have hl := helper_linear hi ht
  have hs := helper_sq (show (3 : ℝ) ≤ imax by linarith)
  have hpos : 0 < (imax + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  -- `(1 + t/(16 i)) (i+1)² ≤ (i+1)² + i t/8 ≤ i² + i t/2`
  have key : t / (16 * imax) * (imax + 1) ^ 2 ≤ imax * t / 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : t * (imax + 1) ^ 2 ≤ t * (2 * imax ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith
  nlinarith

/-- Proof of Theorem `thm:clique-size`, combined bound: for
`i_max - t/4 ≤ j`, `i = i_max + t`, `6 ≤ t ≤ i_max`, `i_max ≥ 4` and
`i_max ≤ x_n < i_max + 1`, one has `ij/x_n² ≥ 1 + t/(16 i_max)`. -/
theorem ij_div_xsq_lower {imax t i j x : ℝ} (hi4 : 4 ≤ imax) (ht : 6 ≤ t) (hti : t ≤ imax)
    (hx1 : imax ≤ x) (hx2 : x < imax + 1)
    (hj : imax - t / 4 ≤ j) (hi : i = imax + t) :
    1 + t / (16 * imax) ≤ i * j / x ^ 2 := by
  have hij := ij_lower (by linarith) (by linarith) hti hj hi
  have hr := ratio_lower hi4 ht
  have hxpos : 0 < x := by linarith
  have hnum : 0 ≤ imax ^ 2 + imax * t / 2 := by positivity
  have h1 : (imax ^ 2 + imax * t / 2) / (imax + 1) ^ 2 ≤ (imax ^ 2 + imax * t / 2) / x ^ 2 :=
    div_le_div_of_nonneg_left hnum (by positivity)
      (pow_le_pow_left₀ hxpos.le hx2.le 2)
  have h2 : (imax ^ 2 + imax * t / 2) / x ^ 2 ≤ i * j / x ^ 2 :=
    div_le_div_of_nonneg_right hij (by positivity)
  linarith

/-- Proof of Theorem `thm:clique-size`: `log(1+u) ≥ u/2` for `0 ≤ u ≤ 1`. -/
theorem log_one_add_ge_half {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u / 2 ≤ log (1 + u) := by
  -- `exp(u/2) ≤ 1 + u` on `[0,1]`, by convexity of `exp` on `[0,1]`
  -- reduced to the bound `exp v ≤ 1 + v + v²` for `0 ≤ v ≤ 1/2`.
  rw [le_log_iff_exp_le (by linarith)]
  have hv0 : 0 ≤ u / 2 := by linarith
  have hv1 : u / 2 ≤ 1 := by linarith
  have h := Real.exp_bound' hv0 hv1 (n := 2) (by norm_num)
  have hs : ∑ i ∈ Finset.range 2, (u / 2) ^ i / (Nat.factorial i) = 1 + u / 2 := by
    simp [Finset.sum_range_succ]
  rw [hs] at h
  norm_num at h
  nlinarith

/-- Proof of Theorem `thm:clique-size`, bound on `q_{i_max+t}` for
`6 ≤ t ≤ i_max`: if the factors indexed by a sub-`Finset` `T ⊆ s` with
`|T| ≥ t/4` (in the paper `T = {i_max-⌊t/4⌋, …, i_max}`, of cardinality
`⌊t/4⌋+1`) lie in `[0, (1+t/(16 i_max))^(-ρ)]`, and the remaining factors
lie in `[0,1]`, then the product is at most `exp(-t²/(128(γ-1) i_max))`.
This is the chain `(1+u)^(-(⌊t/4⌋+1)ρ) ≤ (1+u)^(-tρ/4)
= exp(-(tρ/4) log(1+u)) ≤ exp(-t²/(128(γ-1) i_max))` with
`u = t/(16 i_max) ≤ 1/16`. -/
theorem q_product_bound {ι : Type*} [DecidableEq ι] (s T : Finset ι) (f : ι → ℝ) {γ imax t : ℝ}
    (hγ : 1 < γ) (ht : 6 ≤ t) (hti : t ≤ imax) (hTs : T ⊆ s)
    (hcard : t / 4 ≤ (T.card : ℝ))
    (hT0 : ∀ j ∈ T, 0 ≤ f j)
    (hT1 : ∀ j ∈ T, f j ≤ (1 + t / (16 * imax)) ^ (-(1 / (γ - 1))))
    (hs0 : ∀ j ∈ s \ T, 0 ≤ f j) (hs1 : ∀ j ∈ s \ T, f j ≤ 1) :
    ∏ j ∈ s, f j ≤ exp (-(t ^ 2 / (128 * (γ - 1) * imax))) := by
  have himax : 0 < imax := by linarith
  have hg : 0 < γ - 1 := by linarith
  set u := t / (16 * imax) with hu
  set ρ := 1 / (γ - 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]; linarith
  have hb : 0 < 1 + u := by linarith
  -- split the product
  rw [← Finset.prod_sdiff hTs]
  have hrest : ∏ j ∈ s \ T, f j ≤ 1 := Finset.prod_le_one₀ hs0 hs1
  have hrest0 : 0 ≤ ∏ j ∈ s \ T, f j := Finset.prod_nonneg hs0
  have hT : ∏ j ∈ T, f j ≤ ((1 + u) ^ (-ρ)) ^ T.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ hT0 hT1
  have hT0' : 0 ≤ ∏ j ∈ T, f j := Finset.prod_nonneg hT0
  -- `((1+u)^(-ρ))^|T| = (1+u)^(-ρ|T|) ≤ (1+u)^(-ρ t/4)`
  have hpow : ((1 + u) ^ (-ρ)) ^ T.card = (1 + u) ^ (-ρ * T.card) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  have hmono : (1 + u) ^ (-ρ * T.card) ≤ (1 + u) ^ (-ρ * (t / 4)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    nlinarith
  have hexp : (1 + u) ^ (-ρ * (t / 4)) = exp (-ρ * (t / 4) * log (1 + u)) := by
    rw [Real.rpow_def_of_pos hb]; ring_nf
  have hlog := log_one_add_ge_half hu0 hu1
  have hfin : exp (-ρ * (t / 4) * log (1 + u)) ≤ exp (-(t ^ 2 / (128 * (γ - 1) * imax))) := by
    apply Real.exp_le_exp.mpr
    have h1 : -ρ * (t / 4) * log (1 + u) ≤ -ρ * (t / 4) * (u / 2) := by
      have : 0 ≤ ρ * (t / 4) := by positivity
      nlinarith
    have h2 : -ρ * (t / 4) * (u / 2) = -(t ^ 2 / (128 * (γ - 1) * imax)) := by
      rw [hρ, hu]; field_simp; ring
    linarith
  calc (∏ j ∈ s \ T, f j) * ∏ j ∈ T, f j ≤ 1 * ∏ j ∈ T, f j :=
        mul_le_mul_of_nonneg_right hrest hT0'
    _ ≤ (1 + u) ^ (-ρ * T.card) := by rw [one_mul, ← hpow]; exact hT
    _ ≤ exp (-(t ^ 2 / (128 * (γ - 1) * imax))) := by
        rw [hexp] at hmono; linarith

/-- Proof of Theorem `thm:clique-size`, the index set: for natural
`t ≤ 4 i_max` the block `{i_max - ⌊t/4⌋, …, i_max}` has `⌊t/4⌋ + 1` elements,
which is at least `t/4`. -/
theorem block_card (imax t : ℕ) (h : t / 4 ≤ imax) :
    (Finset.Icc (imax - t / 4) imax).card = t / 4 + 1 ∧
      ((t : ℝ) / 4 ≤ ((Finset.Icc (imax - t / 4) imax).card : ℝ)) := by
  have hc : (Finset.Icc (imax - t / 4) imax).card = t / 4 + 1 := by
    rw [Nat.card_Icc]; omega
  refine ⟨hc, ?_⟩
  rw [hc]
  have h4 : (t : ℝ) / 4 ≤ ((t / 4 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := t) (show 0 < 4 by norm_num)
    have h' : (t : ℝ) < ((t / 4 : ℕ) : ℝ) * 4 + 4 := by exact_mod_cast this
    linarith
  push_cast
  exact h4

/-- Reindexing `Σ_{t=1}^M g(t) = Σ_{i<M} g(i+1)`. -/
private theorem sum_Icc_one_eq_range (g : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.Icc 1 M, g t = ∑ i ∈ Finset.range M, g (i + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

/-- Proof of Theorem `thm:clique-size`, third term: for `c > 0`,
`Σ_{t=1}^{M} exp(-t²/c) ≤ ∫_0^∞ exp(-u²/c) du = √(π c)/2`
(sum of a nonincreasing function versus its integral, then the
half-line Gaussian integral). -/
theorem gauss_sum_le {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ t ∈ Finset.Icc 1 M, exp (-((t : ℝ) ^ 2 / c)) ≤ √(π * c) / 2 := by
  set g : ℝ → ℝ := fun x => exp (-(c⁻¹) * x ^ 2) with hg
  have hgx : ∀ x : ℝ, exp (-(x ^ 2 / c)) = g x := by
    intro x; simp only [hg]; congr 1; field_simp
  rw [sum_Icc_one_eq_range (fun t => exp (-((t : ℝ) ^ 2 / c)))]
  simp only [hgx]
  have hanti : AntitoneOn g (Icc (0 : ℝ) (0 + M)) := by
    intro x hx y hy hxy
    simp only [hg]
    apply Real.exp_le_exp.mpr
    have hx0 : 0 ≤ x := hx.1
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    have hci : 0 < c⁻¹ := inv_pos.mpr hc
    nlinarith
  have h1 := hanti.sum_le_integral
  simp only [zero_add] at h1
  have hint : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (inv_pos.mpr hc)).integrableOn
  have h2 : ∫ x in (0 : ℝ)..M, g x ≤ ∫ x in Ioi (0 : ℝ), g x := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg M)]
    apply setIntegral_mono_set hint
    · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
    · exact Filter.Eventually.of_forall Ioc_subset_Ioi_self
  have h3 : ∫ x in Ioi (0 : ℝ), g x = √(π * c) / 2 := by
    simp only [hg]
    rw [integral_gaussian_Ioi, div_inv_eq_mul]
  linarith

/-- Proof of Theorem `thm:clique-size`, third term: the sum actually used,
`Σ_{t=6}^{M} exp(-t²/c) ≤ √(π c)/2` (nonnegative summands). -/
theorem gauss_sum_from_six_le {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ t ∈ Finset.Icc 6 M, exp (-((t : ℝ) ^ 2 / c)) ≤ √(π * c) / 2 := by
  refine le_trans ?_ (gauss_sum_le hc M)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [Finset.mem_Icc] at ht ⊢
    omega
  · intro _ _ _; exact (Real.exp_pos _).le

/-- Proof of Theorem `thm:clique-size`, third term: the value of the
Gaussian integral with `c = 128(γ-1) i_max`,
`√(π · 128(γ-1) i_max)/2 = √(32 π (γ-1) i_max)`. -/
theorem gauss_constant (γ m : ℝ) :
    √(π * (128 * (γ - 1) * m)) / 2 = √(32 * π * (γ - 1) * m) := by
  have h : π * (128 * (γ - 1) * m) = 4 * (32 * π * (γ - 1) * m) := by ring
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, Real.sqrt_mul (by norm_num), h4]
  ring

/-- The connection probability `p_{ij} = min((x_n²/(ij))^ρ, 1)` of `eq:pij`. -/
noncomputable def pij (x ρ i j : ℝ) : ℝ := min ((x ^ 2 / (i * j)) ^ ρ) 1

/-- Proof of Theorem `thm:clique-size`, fourth term: `p_{ij}` is
nonincreasing in `i > 0` for every fixed `j > 0` (and `ρ ≥ 0`, in the
paper `ρ = 1/(γ-1) > 0`). -/
theorem pij_antitoneOn (x ρ j : ℝ) (hρ : 0 ≤ ρ) (hj : 0 < j) :
    AntitoneOn (fun i => pij x ρ i j) (Ioi 0) := by
  intro i hi i' hi' hii'
  simp only [pij]
  apply min_le_min_right
  have hi0 : (0 : ℝ) < i := hi
  have hi0' : (0 : ℝ) < i' := hi'
  apply Real.rpow_le_rpow (by positivity) _ hρ
  apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
  exact mul_le_mul_of_nonneg_right hii' hj.le

/-- Proof of Theorem `thm:clique-size`, bound on `q_{i_max+t}`, second
line: if `ij/x_n² ≥ 1 + u` with `u ≥ 0` (Theorem `ij_div_xsq_lower`, with
`u = t/(16 i_max)`), then `p_{ij} ≤ (x_n²/(ij))^ρ ≤ (1+u)^(-ρ)`. -/
theorem pij_le_of_ratio {x ρ i j u : ℝ} (hx : 0 < x) (hi : 0 < i) (hj : 0 < j)
    (hρ : 0 ≤ ρ) (hu : 0 ≤ u) (h : 1 + u ≤ i * j / x ^ 2) :
    pij x ρ i j ≤ (1 + u) ^ (-ρ) := by
  refine (min_le_left _ _).trans ?_
  have hb : 0 < 1 + u := by linarith
  have h' : x ^ 2 / (i * j) ≤ (1 + u)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb, inv_div]
    exact h
  rw [Real.rpow_neg hb.le, ← Real.inv_rpow hb.le]
  exact Real.rpow_le_rpow (by positivity) h' hρ

/-- Proof of Theorem `thm:clique-size`, fourth term: hence
`q_i = Π_{j=1}^{i_max} p_{ij}` is nonincreasing in `i > 0`. -/
theorem qi_antitoneOn (x ρ : ℝ) (imax : ℕ) (hρ : 0 ≤ ρ) :
    AntitoneOn (fun i => ∏ j ∈ Finset.Icc 1 imax, pij x ρ i j) (Ioi 0) := by
  intro i hi i' hi' hii'
  apply Finset.prod_le_prod₀
  · intro j _
    simp only [pij]
    have : (0 : ℝ) < i' := hi'
    exact le_min (Real.rpow_nonneg (div_nonneg (sq_nonneg _)
      (mul_nonneg this.le (Nat.cast_nonneg _))) _) zero_le_one
  · intro j hj
    have hj0 : (0 : ℝ) < j := by
      simp only [Finset.mem_Icc] at hj; exact_mod_cast hj.1
    exact pij_antitoneOn x ρ j hρ hj0 hi hi' hii'

/-! ### Proof of Theorem `thm:clique-weight` -/

/-- Proof of Theorem `thm:clique-weight`: if every `w_d ≤ √S` for
`d ∈ D` then `Σ_{d∈D} w_d ≤ √S |D|`. -/
theorem sum_le_sqrt_mul_card {ι : Type*} (D : Finset ι) (w : ι → ℝ) (S : ℝ)
    (h : ∀ d ∈ D, w d ≤ √S) : ∑ d ∈ D, w d ≤ √S * D.card := by
  have := Finset.sum_le_card_nsmul D w (√S) h
  rw [nsmul_eq_mul] at this
  linarith

/-- Proof of Theorem `thm:clique-weight`: the exponent of
`√(S i_max) = Θ(n^((1 + (3-γ)/2)/2))` is `(5-γ)/4`. -/
theorem clique_weight_exponent (γ : ℝ) : (1 + (3 - γ) / 2) / 2 = (5 - γ) / 4 := by ring

/-- Proof of Theorem `thm:clique-weight`:
`(4-γ)/2 - (5-γ)/4 = (3-γ)/4 > 0` for `γ < 3`. -/
theorem clique_weight_gap {γ : ℝ} (h3 : γ < 3) :
    (4 - γ) / 2 - (5 - γ) / 4 = (3 - γ) / 4 ∧ 0 < (4 - γ) / 2 - (5 - γ) / 4 := by
  constructor
  · ring
  · linarith

/-! ### Proof of Lemma `lemma:W` and inequality `eqn:S-sharp` -/

/-- Text before `eqn:S-sharp`: `∫_1^m t^(-ρ) dt = (m^(1-ρ) - 1)/(1-ρ)`
for `ρ < 1`. -/
theorem integral_rpow_neg_eq {ρ : ℝ} (h1 : ρ < 1) (m : ℝ) :
    ∫ t in (1 : ℝ)..m, t ^ (-ρ) = (m ^ (1 - ρ) - 1) / (1 - ρ) := by
  rw [integral_rpow (Or.inl (by linarith))]
  rw [show -ρ + 1 = 1 - ρ by ring, Real.one_rpow]

/-- Proof of Lemma `lemma:W` and text before `eqn:S-sharp`: for
`0 < ρ < 1` and an integer `m ≥ 1`,
`∫_1^m t^(-ρ) dt ≤ Σ_{i=1}^m i^(-ρ) ≤ 1 + ∫_1^m t^(-ρ) dt`
(the sum is written `Σ_{i<m} (i+1)^(-ρ)`). -/
theorem sum_rpow_neg_bounds {ρ : ℝ} (h0 : 0 < ρ) (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (1 : ℝ)..m, t ^ (-ρ) ≤ ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (-ρ) ∧
      ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (-ρ) ≤ 1 + ∫ t in (1 : ℝ)..m, t ^ (-ρ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcast : ((k + 1 : ℕ) : ℝ) = 1 + k := by push_cast; ring
  rw [hcast]
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-ρ)) (Icc 1 (1 + k)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  constructor
  · have h1 := hanti.integral_le_sum
    rw [Finset.sum_range_succ]
    have hlast : 0 ≤ ((k : ℝ) + 1) ^ (-ρ) := by positivity
    have heq : ∑ i ∈ Finset.range k, (1 + (i : ℝ)) ^ (-ρ) =
        ∑ i ∈ Finset.range k, ((i : ℝ) + 1) ^ (-ρ) := by
      apply Finset.sum_congr rfl; intro i _; rw [add_comm]
    linarith
  · have h1 := hanti.sum_le_integral
    rw [Finset.sum_range_succ']
    have heq : ∑ i ∈ Finset.range k, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-ρ) =
        ∑ i ∈ Finset.range k, (((i + 1 : ℕ) : ℝ) + 1) ^ (-ρ) := by
      apply Finset.sum_congr rfl; intro i _; rw [add_comm]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow] at h1 ⊢
    push_cast at heq h1 ⊢
    linarith

/-- Inequality `eqn:S-sharp`: with `ρ = 1/(γ-1)`, `w_max = n^ρ` and
`S = n^ρ Σ_{i=1}^n i^(-ρ)`, for `γ ∈ (2,3)` and `n ≥ 1`,
`(γ-1)/(γ-2) n - (γ-1)/(γ-2) w_max ≤ S ≤ (γ-1)/(γ-2) n - w_max/(γ-2)`. -/
theorem S_sharp {γ : ℝ} (h2 : 2 < γ) (n : ℕ) (hn : 1 ≤ n) :
    (γ - 1) / (γ - 2) * n - (γ - 1) / (γ - 2) * (n : ℝ) ^ (1 / (γ - 1)) ≤
        (n : ℝ) ^ (1 / (γ - 1)) * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-(1 / (γ - 1))) ∧
      (n : ℝ) ^ (1 / (γ - 1)) * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-(1 / (γ - 1))) ≤
        (γ - 1) / (γ - 2) * n - (n : ℝ) ^ (1 / (γ - 1)) / (γ - 2) := by
  set ρ := 1 / (γ - 1) with hρ
  have hg1 : 0 < γ - 1 := by linarith
  have hg2 : 0 < γ - 2 := by linarith
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hg1]; linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo, hhi⟩ := sum_rpow_neg_bounds hρ0 n hn
  rw [integral_rpow_neg_eq hρ1] at hlo hhi
  set w := (n : ℝ) ^ ρ with hw
  have hwpos : 0 < w := by positivity
  have hwn : w * (n : ℝ) ^ (1 - ρ) = n := by
    rw [hw, ← Real.rpow_add hnpos, show ρ + (1 - ρ) = 1 by ring, Real.rpow_one]
  have h1ρ : 1 - ρ = (γ - 2) / (γ - 1) := by rw [hρ]; field_simp; ring
  have hkey : w * (((n : ℝ) ^ (1 - ρ) - 1) / (1 - ρ)) = (γ - 1) / (γ - 2) * (n - w) := by
    rw [mul_div_assoc', mul_sub, hwn, mul_one, h1ρ]
    field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hwpos.le
    rw [hkey] at this
    linarith
  · have := mul_le_mul_of_nonneg_left hhi hwpos.le
    rw [mul_add, hkey, mul_one] at this
    have he : w + (γ - 1) / (γ - 2) * (n - w) = (γ - 1) / (γ - 2) * n - w / (γ - 2) := by
      field_simp; ring
    linarith

/-- Text after `eqn:S-sharp`: for `γ > 1`, the exponent
`(3-γ)/2 - (γ-2)/(γ-1)` of the correction is positive iff `γ² - 2γ - 1 < 0`. -/
theorem sharp_exponent_pos_iff {γ : ℝ} (h1 : 1 < γ) :
    0 < (3 - γ) / 2 - (γ - 2) / (γ - 1) ↔ γ ^ 2 - 2 * γ - 1 < 0 := by
  have hg : 0 < γ - 1 := by linarith
  have h : (3 - γ) / 2 - (γ - 2) / (γ - 1) = -(γ ^ 2 - 2 * γ - 1) / (2 * (γ - 1)) := by
    field_simp; ring
  rw [h, lt_div_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith

/-- Text after `eqn:S-sharp`: for `γ > 2`, `γ² - 2γ - 1 < 0` iff `γ < 1 + √2`. -/
theorem quad_neg_iff {γ : ℝ} (h2 : 2 < γ) : γ ^ 2 - 2 * γ - 1 < 0 ↔ γ < 1 + √2 := by
  have h0 : (0 : ℝ) ≤ γ - 1 := by linarith
  constructor
  · intro h
    have := (Real.lt_sqrt h0).mpr (by nlinarith : (γ - 1) ^ 2 < 2)
    linarith
  · intro h
    have := (Real.lt_sqrt h0).mp (by linarith : γ - 1 < √2)
    nlinarith

/-- Proof of Lemma `lemma:W`, last step: `W(C̄_n)/S ∼ S^((4-γ)/2 - 1)`
with `(4-γ)/2 - 1 = (2-γ)/2`. -/
theorem lemmaW_last_exponent (γ : ℝ) : (4 - γ) / 2 - 1 = (2 - γ) / 2 := by ring

/-! ### Corollary `cor:certified-halo-weight` -/

/-- Proof of Corollary `cor:certified-halo-weight`, closed form: the
exponent `1 + (γ-2)((4-γ)/2 - 1)` of `S (W/S)^(γ-2)` with
`W ∼ S^((4-γ)/2)` equals `1 - (γ-2)²/2`. -/
theorem certified_halo_weight_closed_exponent (γ : ℝ) :
    1 + (γ - 2) * ((4 - γ) / 2 - 1) = 1 - (γ - 2) ^ 2 / 2 := by ring

/-! ### The threshold `h_n` (Section `sec:halocentralclique`) -/

/-- Text after the definition of `h_n` (Section `sec:halocentralclique`):
with `w_i = (n/i)^ρ`, `w_1 = n^ρ`, `ρ = 1/(γ-1)`,
`w_i w_1 ≥ S ↔ i ≤ n² S^(-(γ-1))` (`= x_n²`). -/
theorem hn_role {n S i γ : ℝ} (hn : 0 < n) (hS : 0 < S) (hi : 0 < i) (hγ : 1 < γ) :
    S ≤ (n / i) ^ (1 / (γ - 1)) * n ^ (1 / (γ - 1)) ↔ i ≤ n ^ 2 * S ^ (-(γ - 1)) := by
  have hg : 0 < γ - 1 := by linarith
  rw [← Real.mul_rpow (by positivity) hn.le, one_div,
    Real.le_rpow_inv_iff_of_pos hS.le (by positivity) hg, Real.rpow_neg hS.le]
  have hP : 0 < S ^ (γ - 1) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hP, ← le_div_iff₀' hi]
  have : n / i * n = n ^ 2 / i := by ring
  rw [this]

/-! ### Remark `rem:whaloweight-hyp` -/

/-- Remark `rem:whaloweight-hyp`, condition (b): if `0 ≤ w_max ≤ W` and
`S > 0` then `w_max W/S ≥ w_max²/S`. -/
theorem whaloweight_hyp_b {wmax W S : ℝ} (h0 : 0 ≤ wmax) (hS : 0 < S) (h : wmax ≤ W) :
    wmax ^ 2 / S ≤ wmax * W / S :=
  div_le_div_of_nonneg_right (by nlinarith) hS.le

/-- Remark `rem:whaloweight-hyp`, condition (b): with `w_max = n^(1/(γ-1))`,
`n ≥ 1`, `γ > 2` and `0 < S ≤ (γ-1)/(γ-2) n` (as given by `eqn:S-sharp`),
`w_max²/S ≥ ((γ-2)/(γ-1)) n^((3-γ)/(γ-1))`. -/
theorem wmax_sq_div_S_lower {γ n S : ℝ} (h2 : 2 < γ) (hn : 1 ≤ n) (hS0 : 0 < S)
    (hS : S ≤ (γ - 1) / (γ - 2) * n) :
    (γ - 2) / (γ - 1) * n ^ ((3 - γ) / (γ - 1)) ≤ (n ^ (1 / (γ - 1))) ^ 2 / S := by
  have hg1 : 0 < γ - 1 := by linarith
  have hg2 : 0 < γ - 2 := by linarith
  have hnpos : 0 < n := by linarith
  have hsq : (n ^ (1 / (γ - 1))) ^ 2 = n * n ^ ((3 - γ) / (γ - 1)) := by
    have hadd : n * n ^ ((3 - γ) / (γ - 1)) = n ^ (1 + (3 - γ) / (γ - 1)) := by
      rw [Real.rpow_add hnpos, Real.rpow_one]
    rw [← Real.rpow_mul_natCast hnpos.le, hadd]
    congr 1
    field_simp
    push_cast
    ring
  rw [hsq, le_div_iff₀ hS0]
  calc (γ - 2) / (γ - 1) * n ^ ((3 - γ) / (γ - 1)) * S
      ≤ (γ - 2) / (γ - 1) * n ^ ((3 - γ) / (γ - 1)) * ((γ - 1) / (γ - 2) * n) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = n * n ^ ((3 - γ) / (γ - 1)) := by field_simp

end CliqueSteps

end ChungLuShells
