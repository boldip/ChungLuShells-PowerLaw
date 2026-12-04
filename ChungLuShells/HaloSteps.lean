/-
  The deterministic steps of the proofs of Lemma `lemma:whalo`,
  Lemma `lemma:whaloweight` (appendix) and Lemma `lemma:uniform`
  (main text), stated as they are used in the paper.

  Notation: `γ ∈ (2,3)`, `ρ = 1/(γ-1)`, `w_i = (n/i)^ρ`, `w_max = n^ρ`,
  `S = ∑ w_i`, `X` a set of vertices, `W = ∑_{x∈X} w_x`,
  `x_v = w_v W / S`, `M = Γ(3-γ) S (W/S)^(γ-2)`, `w* = max_{x∈X} w_x`.

  Vertices are an arbitrary `Fintype ι`; probabilities are abstract
  reals `P v` satisfying the bounds proved on paper from independence,
  so that only the deterministic bookkeeping is checked here.
-/
import Mathlib
import ChungLuShells.Sandwich
import ChungLuShells.GammaIntegral

open Real MeasureTheory Set Finset

namespace ChungLuShells

namespace HaloSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-! ### Lemma `lemma:whalo` -/

/-- Lemma `lemma:whalo`, Step 1: `∑_{v∉X} (W/S) w_v = (W/S)(S - W)`,
with `S = ∑_all w` and `W = ∑_X w`. -/
theorem whalo_step1_sum (w : ι → ℝ) (X : Finset ι) :
    ∑ v ∈ Xᶜ, (∑ x ∈ X, w x) / (∑ i, w i) * w v
      = (∑ x ∈ X, w x) / (∑ i, w i) * ((∑ i, w i) - ∑ x ∈ X, w x) := by
  rw [← Finset.mul_sum, ← Finset.sum_compl_add_sum X w]
  ring

/-- Lemma `lemma:whalo`, Step 1, last equality: `(W/S)(S-W) = W(1 - W/S)`
(for `S ≠ 0`). -/
theorem whalo_step1_rewrite {W S : ℝ} (hS : S ≠ 0) :
    W / S * (S - W) = W * (1 - W / S) := by
  field_simp

/-- Lemma `lemma:whalo`, Step 1, the upper bound on `E|∂X|`: if
`P v ≤ x_v = w_v W / S` for every `v ∉ X`, then
`∑_{v∉X} P v ≤ W (1 - W/S)`. -/
theorem whalo_step1_upper (w P : ι → ℝ) (X : Finset ι) (hS : (∑ i, w i) ≠ 0)
    (hP : ∀ v ∈ Xᶜ, P v ≤ w v * (∑ x ∈ X, w x) / (∑ i, w i)) :
    ∑ v ∈ Xᶜ, P v ≤ (∑ x ∈ X, w x) * (1 - (∑ x ∈ X, w x) / (∑ i, w i)) := by
  rw [← whalo_step1_rewrite hS, ← whalo_step1_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [div_mul_eq_mul_div, mul_comm (∑ x ∈ X, w x) (w v)]
  exact hP v hv

/-- Lemma `lemma:whalo`, Step 2, Case B: for `p_u ∈ [0,1]`,
`∏_{u∈X} (1 - p_u) ≤ exp (-∑_{u∈X} p_u)`. -/
theorem whalo_step2_prod_le (p : ι → ℝ) (X : Finset ι)
    (_h0 : ∀ u ∈ X, 0 ≤ p u) (h1 : ∀ u ∈ X, p u ≤ 1) :
    ∏ u ∈ X, (1 - p u) ≤ exp (-∑ u ∈ X, p u) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun u hu => by linarith [h1 u hu])
    (fun u _ => one_sub_le_exp_neg (p u))

/-- Lemma `lemma:whalo`, Step 3: with `g(x) = x - (1 - e^(-x))`,
`∑_{v∉X} (1 - e^(-x_v)) = ∑_{v∉X} x_v - ∑_{v∉X} g(x_v)`. -/
theorem whalo_step3_eq (x : ι → ℝ) (X : Finset ι) :
    ∑ v ∈ Xᶜ, (1 - exp (-x v)) = ∑ v ∈ Xᶜ, x v - ∑ v ∈ Xᶜ, gfun (x v) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold gfun; ring

/-- Lemma `lemma:whalo`, Step 3: since `g ≥ 0` the waste sum can be
extended to all vertices:
`∑_{v∉X} (1 - e^(-x_v)) ≥ ∑_{v∉X} x_v - ∑_all g(x_v)`. -/
theorem whalo_step3_le (x : ι → ℝ) (X : Finset ι) :
    ∑ v ∈ Xᶜ, x v - ∑ i, gfun (x i) ≤ ∑ v ∈ Xᶜ, (1 - exp (-x v)) := by
  rw [whalo_step3_eq]
  have : ∑ v ∈ Xᶜ, gfun (x v) ≤ ∑ i, gfun (x i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => gfun_nonneg _)
  linarith

/-- Lemma `lemma:whalo`, Step 4: `f(1) = h(w_max W/S) ≤ w_max W/S`,
from `h(x) = min (x, x²/2) ≤ x`. -/
theorem hfun_le_self (x : ℝ) : hfun x ≤ x := min_le_left _ _

/-- Lemma `lemma:whalo`, Conclusion: `w_max / n = n^(-(γ-2)/(γ-1))`
with `w_max = n^(1/(γ-1))`, for `n > 0`. -/
theorem wmax_div_n {γ n : ℝ} (hγ : γ ≠ 1) (hn : 0 < n) :
    n ^ (1 / (γ - 1)) / n = n ^ (-((γ - 2) / (γ - 1))) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [← Real.rpow_sub_one hn.ne']
  congr 1
  field_simp
  ring

/-- `w_max^(γ-1) = n` for `w_max = n^(1/(γ-1))`, `n ≥ 0`. -/
theorem wmax_rpow {γ n : ℝ} (hγ : γ ≠ 1) (hn : 0 ≤ n) :
    (n ^ (1 / (γ - 1))) ^ (γ - 1) = n := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [← Real.rpow_mul hn, one_div, inv_mul_cancel₀ hγ1, Real.rpow_one]

/-- Lemma `lemma:whalo`, Conclusion: `w_max/S ≤ w_max/n` when
`0 < n ≤ S` and `w_max ≥ 0`. -/
theorem wmax_div_S_le {wmax n S : ℝ} (hw : 0 ≤ wmax) (hn : 0 < n) (hnS : n ≤ S) :
    wmax / S ≤ wmax / n :=
  div_le_div_of_nonneg_left hw hn hnS

/-! ### Lemma `lemma:whaloweight`, Step 1 -/

/-- Lemma `lemma:whaloweight`, Step 1: with `L = ∑_all w_i (1 - e^(-x_i))`,
`∑_{v∉X} w_v (1 - e^(-x_v)) = L - ∑_{v∈X} w_v (1 - e^(-x_v)) ≥ L - W`
(using `w_v ≥ 0` on `X` and `1 - e^(-x) ≤ 1`). -/
theorem whaloweight_step1 (w x : ι → ℝ) (X : Finset ι) (hw : ∀ v ∈ X, 0 ≤ w v) :
    (∑ i, w i * (1 - exp (-x i))) - ∑ v ∈ X, w v
      ≤ ∑ v ∈ Xᶜ, w v * (1 - exp (-x v)) := by
  have hsplit := Finset.sum_compl_add_sum X (fun i => w i * (1 - exp (-x i)))
  have hX : ∑ v ∈ X, w v * (1 - exp (-x v)) ≤ ∑ v ∈ X, w v := by
    refine Finset.sum_le_sum fun v hv => ?_
    have : 1 - exp (-x v) ≤ 1 := by linarith [exp_pos (-x v)]
    simpa using mul_le_mul_of_nonneg_left this (hw v hv)
  linarith

/-- Lemma `lemma:whaloweight`, Step 1, with the probabilities: if
`P v ≥ 1 - e^(-x_v)` for `v ∉ X` (Step 2 of `lemma:whalo`) and the
weights are nonnegative, then `H = ∑_{v∉X} w_v P v ≥ L - W`. -/
theorem whaloweight_step1_H (w x P : ι → ℝ) (X : Finset ι) (hw : ∀ v, 0 ≤ w v)
    (hP : ∀ v ∈ Xᶜ, 1 - exp (-x v) ≤ P v) :
    (∑ i, w i * (1 - exp (-x i))) - ∑ v ∈ X, w v ≤ ∑ v ∈ Xᶜ, w v * P v := by
  refine le_trans (whaloweight_step1 w x X (fun v _ => hw v)) ?_
  exact Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hP v hv) (hw v)

/-! ### Lemma `lemma:whaloweight`, Step 2 -/

/-- Lemma `lemma:whaloweight`, Step 2 (light vertices): for
`p_u ∈ [0,1/2]`, `∏ (1 - p_u) ≥ exp(-∑ p_u) · exp(-∑ p_u²)`. -/
theorem whaloweight_step2_prod_ge (p : ι → ℝ) (X : Finset ι)
    (h0 : ∀ u ∈ X, 0 ≤ p u) (h2 : ∀ u ∈ X, p u ≤ 1 / 2) :
    exp (-∑ u ∈ X, p u) * exp (-∑ u ∈ X, p u ^ 2) ≤ ∏ u ∈ X, (1 - p u) := by
  rw [← Real.exp_add, show -∑ u ∈ X, p u + -∑ u ∈ X, p u ^ 2
      = ∑ u ∈ X, (-p u - p u ^ 2) by rw [← Finset.sum_neg_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; rfl, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun u _ => (exp_pos _).le)
    (fun u hu => exp_neg_sub_sq_le_one_sub (h0 u hu) (h2 u hu))

/-- Lemma `lemma:whaloweight`, Step 2: with `p_{uv} = w_u w_v / S`,
`ε_v = ∑_{u∈X} p_{uv}² = (w_v²/S²) ∑_{u∈X} w_u²`. -/
theorem whaloweight_step2_eps_eq (w : ι → ℝ) (X : Finset ι) (S : ℝ) (v : ι) :
    ∑ u ∈ X, (w u * w v / S) ^ 2 = w v ^ 2 / S ^ 2 * ∑ u ∈ X, w u ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- Lemma `lemma:whaloweight`, Step 2: `ε_v ≤ w_v² w* W / S²` when
`0 ≤ w_u ≤ w*` on `X`. -/
theorem whaloweight_step2_eps_le (w : ι → ℝ) (X : Finset ι) (S wstar : ℝ) (v : ι)
    (hw0 : ∀ u ∈ X, 0 ≤ w u) (hw : ∀ u ∈ X, w u ≤ wstar) :
    w v ^ 2 / S ^ 2 * ∑ u ∈ X, w u ^ 2
      ≤ w v ^ 2 * wstar * (∑ u ∈ X, w u) / S ^ 2 := by
  have h : ∑ u ∈ X, w u ^ 2 ≤ wstar * ∑ u ∈ X, w u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hw u hu) (hw0 u hu)
  have hc : 0 ≤ w v ^ 2 / S ^ 2 := by positivity
  calc w v ^ 2 / S ^ 2 * ∑ u ∈ X, w u ^ 2 ≤ w v ^ 2 / S ^ 2 * (wstar * ∑ u ∈ X, w u) :=
        mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

/-- Lemma `lemma:whaloweight`, Step 2:
`1 - e^(-x) e^(-ε) = (1 - e^(-x)) + e^(-x) (1 - e^(-ε))
  ≤ (1 - e^(-x)) + min(1, ε)` for `x, ε ≥ 0`. -/
theorem whaloweight_step2_pointwise {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    1 - exp (-x) * exp (-ε) = (1 - exp (-x)) + exp (-x) * (1 - exp (-ε)) ∧
    1 - exp (-x) * exp (-ε) ≤ (1 - exp (-x)) + min 1 ε := by
  refine ⟨by ring, ?_⟩
  have h1 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h2 : 0 ≤ 1 - exp (-ε) := by
    have : exp (-ε) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have h3 := one_sub_exp_neg_le_min hε
  have : exp (-x) * (1 - exp (-ε)) ≤ 1 * (1 - exp (-ε)) :=
    mul_le_mul_of_nonneg_right h1 h2
  linarith

/-- Lemma `lemma:whaloweight`, Step 2, the whole light-vertex chain:
if `0 ≤ w_u ≤ w*` on `X`, `w_v ≥ 0`, `S > 0` and `v` is light
(`w* w_v ≤ S/2`), then with `p_{uv} = w_u w_v/S`,
`x_v = w_v W/S` and `c = w* W/S²`,
`1 - ∏_{u∈X} (1 - p_{uv}) ≤ (1 - e^(-x_v)) + min(1, c w_v²)`. -/
theorem whaloweight_step2_light (w : ι → ℝ) (X : Finset ι) (S wstar : ℝ) (v : ι)
    (hS : 0 < S) (hw0 : ∀ u ∈ X, 0 ≤ w u) (hw : ∀ u ∈ X, w u ≤ wstar)
    (hv0 : 0 ≤ w v) (hlight : wstar * w v ≤ S / 2) :
    1 - ∏ u ∈ X, (1 - w u * w v / S)
      ≤ (1 - exp (-(w v * (∑ u ∈ X, w u) / S)))
        + min 1 (wstar * (∑ u ∈ X, w u) / S ^ 2 * w v ^ 2) := by
  set p : ι → ℝ := fun u => w u * w v / S with hp
  have hp0 : ∀ u ∈ X, 0 ≤ p u := fun u hu => by
    simp only [hp]; exact div_nonneg (mul_nonneg (hw0 u hu) hv0) hS.le
  have hp2 : ∀ u ∈ X, p u ≤ 1 / 2 := fun u hu => by
    simp only [hp]
    rw [div_le_iff₀ hS]
    have := mul_le_mul_of_nonneg_right (hw u hu) hv0
    linarith
  have hprod := whaloweight_step2_prod_ge p X hp0 hp2
  have hsum : ∑ u ∈ X, p u = w v * (∑ u ∈ X, w u) / S := by
    simp only [hp]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => by ring
  have heps_eq : ∑ u ∈ X, p u ^ 2 = w v ^ 2 / S ^ 2 * ∑ u ∈ X, w u ^ 2 :=
    whaloweight_step2_eps_eq w X S v
  have heps_le := whaloweight_step2_eps_le w X S wstar v hw0 hw
  have hx0 : 0 ≤ w v * (∑ u ∈ X, w u) / S :=
    div_nonneg (mul_nonneg hv0 (Finset.sum_nonneg hw0)) hS.le
  have hε0 : 0 ≤ ∑ u ∈ X, p u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  rw [hsum] at hprod
  have hpt := (whaloweight_step2_pointwise hx0 hε0).2
  have hmin : min 1 (∑ u ∈ X, p u ^ 2)
      ≤ min 1 (wstar * (∑ u ∈ X, w u) / S ^ 2 * w v ^ 2) := by
    apply min_le_min le_rfl
    rw [heps_eq]
    refine le_trans heps_le (le_of_eq ?_)
    ring
  linarith

/-- Lemma `lemma:whaloweight`, Step 2, the summation: split the vertices
outside `X` into light and heavy ones; given the per-vertex bounds
`P v ≤ a v + b v` (light, `a, b ≥ 0`) and `P v ≤ 1` (heavy), and
nonnegative weights, enlarging the nonnegative sums to all vertices gives
`H = ∑_{v∉X} w_v P v ≤ L + E₁ + E₂` with `L = ∑_all w a`,
`E₁ = ∑_all w b`, `E₂ = ∑_{heavy} w`. -/
theorem whaloweight_step2_sum (w P a b : ι → ℝ) (X : Finset ι) (light : ι → Prop)
    [DecidablePred light] (hw : ∀ v, 0 ≤ w v) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hPl : ∀ v ∈ Xᶜ, light v → P v ≤ a v + b v)
    (hPh : ∀ v ∈ Xᶜ, ¬ light v → P v ≤ 1) :
    ∑ v ∈ Xᶜ, w v * P v
      ≤ ∑ i, w i * a i + ∑ i, w i * b i + ∑ i ∈ univ.filter (fun i => ¬ light i), w i := by
  -- pointwise bound by a function whose sum over all vertices is the RHS
  have hpt : ∀ v ∈ Xᶜ, w v * P v
      ≤ w v * a v + w v * b v + (if ¬ light v then w v else 0) := by
    intro v hv
    by_cases hl : light v
    · simp only [hl, not_true_eq_false, ite_false, add_zero]
      have := mul_le_mul_of_nonneg_left (hPl v hv hl) (hw v)
      linarith
    · simp only [hl, not_false_eq_true, ite_true]
      have := mul_le_mul_of_nonneg_left (hPh v hv hl) (hw v)
      have h1 := mul_nonneg (hw v) (ha v)
      have h2 := mul_nonneg (hw v) (hb v)
      linarith
  calc ∑ v ∈ Xᶜ, w v * P v
      ≤ ∑ v ∈ Xᶜ, (w v * a v + w v * b v + (if ¬ light v then w v else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ v, (w v * a v + w v * b v + (if ¬ light v then w v else 0)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro i _ _
        have h1 := mul_nonneg (hw i) (ha i)
        have h2 := mul_nonneg (hw i) (hb i)
        have h3 : 0 ≤ (if ¬ light i then w i else 0) := by
          split_ifs <;> first | exact hw i | exact le_rfl
        linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter]

/-! ### Sums, integrals and substitutions -/

/-- Lemma `lemma:whalo`, Step 4 (sum to integral): for `f` nonincreasing on
`[1,n]` (`n ≥ 1`), `∑_{i=1}^n f(i) ≤ f(1) + ∫_1^n f`, because
`f(i) ≤ ∫_{i-1}^i f` for `i ≥ 2`. Also the upper half of Step 3 of
Lemma `lemma:whaloweight`. -/
theorem sum_le_first_add_integral {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : AntitoneOn f (Icc 1 n)) :
    ∑ i ∈ range n, f ((i : ℝ) + 1) ≤ f 1 + ∫ x in (1 : ℝ)..n, f x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hf' : AntitoneOn f (Icc 1 (1 + (m : ℝ))) := by
    convert hf using 2; push_cast; ring
  have h := hf'.sum_le_integral
  rw [Finset.sum_range_succ']
  have he : ∑ i ∈ range m, f (((i + 1 : ℕ) : ℝ) + 1) = ∑ i ∈ range m, f (1 + ((i + 1 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have hm : (1 : ℝ) + m = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hm] at h
  simp only [Nat.cast_zero, zero_add]
  linarith

/-- Lemma `lemma:whaloweight`, Step 3, lower half: for `f` nonincreasing on
`[1,n]` with `f(n) ≥ 0`, `∫_1^n f ≤ ∑_{i=1}^n f(i)`. -/
theorem integral_le_sum {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hf : AntitoneOn f (Icc 1 n)) (hfn : 0 ≤ f n) :
    ∫ x in (1 : ℝ)..n, f x ≤ ∑ i ∈ range n, f ((i : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hf' : AntitoneOn f (Icc 1 (1 + (m : ℝ))) := by
    convert hf using 2; push_cast; ring
  have h := hf'.integral_le_sum
  have hm : (1 : ℝ) + m = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hm] at h
  rw [Finset.sum_range_succ]
  have he : ∑ i ∈ range m, f (1 + (i : ℝ)) = ∑ i ∈ range m, f ((i : ℝ) + 1) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have hfn' : 0 ≤ f ((m : ℝ) + 1) := by simpa using hfn
  linarith

/-- Lemma `lemma:whalo`, Step 4, and Lemma `lemma:whaloweight`, Step 3: the
change of variables `y = (n/t)^(1/(γ-1))` (i.e. `t = n y^(1-γ)`,
`dt = -(γ-1) n y^(-γ) dy`):
`∫_1^n F((n/t)^ρ) dt = (γ-1) n ∫_1^{n^ρ} F(y) y^(-γ) dy`.
It holds for an arbitrary `F : ℝ → ℝ` (no continuity or integrability
needed: both sides are Bochner integrals and the substitution is a
measurable bijection), so it covers the indicator used for `E₂`. -/
theorem integral_weight_subst {γ n : ℝ} (hγ : 1 < γ) (hn : 1 ≤ n) (F : ℝ → ℝ) :
    ∫ t in (1 : ℝ)..n, F ((n / t) ^ (1 / (γ - 1)))
      = (γ - 1) * n * ∫ y in (1 : ℝ)..n ^ (1 / (γ - 1)), F y * y ^ (-γ) := by
  set ρ := 1 / (γ - 1) with hρ
  have hγ1 : (0 : ℝ) < γ - 1 := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hn0 : 0 < n := by linarith
  have hN : 1 ≤ n ^ ρ := Real.one_le_rpow hn hρ0.le
  set φ : ℝ → ℝ := fun y => n * y ^ (1 - γ) with hφ
  set s : Set ℝ := Icc 1 (n ^ ρ) with hs
  -- key algebra: ((n/t)^ρ)^(1-γ) = t/n and (y^(γ-1))^ρ = y
  have hpow1 : ∀ z : ℝ, 0 ≤ z → (z ^ ρ) ^ (1 - γ) = z⁻¹ := by
    intro z hz
    rw [← Real.rpow_mul hz, show ρ * (1 - γ) = -1 by rw [hρ]; field_simp; ring,
      Real.rpow_neg_one]
  have hpow2 : ∀ y : ℝ, 0 ≤ y → (y ^ (γ - 1)) ^ ρ = y := by
    intro y hy
    rw [← Real.rpow_mul hy, show (γ - 1) * ρ = 1 by rw [hρ]; field_simp, Real.rpow_one]
  have himage : φ '' s = Icc 1 n := by
    ext t
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hy0 : 0 < y := by linarith
      constructor
      · -- n y^(1-γ) ≥ n (n^ρ)^(1-γ) = 1
        have h1 : (n ^ ρ) ^ (1 - γ) ≤ y ^ (1 - γ) :=
          Real.rpow_le_rpow_of_nonpos hy0 hy2 (by linarith)
        rw [hpow1 n hn0.le] at h1
        have : 1 ≤ n * y ^ (1 - γ) := by
          calc (1 : ℝ) = n * n⁻¹ := (mul_inv_cancel₀ hn0.ne').symm
            _ ≤ n * y ^ (1 - γ) := mul_le_mul_of_nonneg_left h1 hn0.le
        exact this
      · have : y ^ (1 - γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
        show n * y ^ (1 - γ) ≤ n
        nlinarith
    · rintro ⟨ht1, ht2⟩
      have ht0 : 0 < t := by linarith
      refine ⟨(n / t) ^ ρ, ⟨?_, ?_⟩, ?_⟩
      · exact Real.one_le_rpow ((one_le_div ht0).mpr ht2) hρ0.le
      · exact Real.rpow_le_rpow (by positivity) (div_le_self hn0.le ht1) hρ0.le
      · show n * ((n / t) ^ ρ) ^ (1 - γ) = t
        rw [hpow1 _ (by positivity), inv_div]
        field_simp
  have hderiv : ∀ y ∈ s, HasDerivWithinAt φ (n * ((1 - γ) * y ^ (1 - γ - 1))) s y := by
    intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; positivity
    exact ((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hy0)).const_mul n).hasDerivWithinAt
  have hinj : InjOn φ s := by
    intro y1 hy1 y2 hy2 h
    have h1 : 0 ≤ y1 := by have := hy1.1; linarith
    have h2 : 0 ≤ y2 := by have := hy2.1; linarith
    have h' : y1 ^ (1 - γ) = y2 ^ (1 - γ) := by
      have := mul_left_cancel₀ hn0.ne' h
      exact this
    have hne : (1 - γ) ≠ 0 := by linarith
    calc y1 = (y1 ^ (1 - γ)) ^ (1 / (1 - γ)) := by
            rw [← Real.rpow_mul h1, mul_one_div_cancel hne, Real.rpow_one]
      _ = (y2 ^ (1 - γ)) ^ (1 / (1 - γ)) := by rw [h']
      _ = y2 := by rw [← Real.rpow_mul h2, mul_one_div_cancel hne, Real.rpow_one]
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj
    (fun t => F ((n / t) ^ ρ))
  rw [himage] at hcv
  rw [intervalIntegral.integral_of_le hn, intervalIntegral.integral_of_le hN,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hcv,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hy0 : 0 < y := by have := hy.1; linarith
  simp only [smul_eq_mul, hφ]
  have harg : n / (n * y ^ (1 - γ)) = y ^ (γ - 1) := by
    rw [show (1 : ℝ) - γ = -(γ - 1) by ring, Real.rpow_neg hy0.le]
    field_simp
  rw [harg, hpow2 y hy0.le, show 1 - γ - 1 = -γ by ring]
  have hpos : 0 ≤ y ^ (-γ) := Real.rpow_nonneg hy0.le _
  rw [abs_of_nonpos (by
    have : (1 - γ) * y ^ (-γ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos
    nlinarith)]
  ring


/-- Lemma `lemma:whaloweight`, Step 4: the integrand `s^(1-γ)(1-e^(-s))`
is integrable on `(0,∞)` (its integral is `Γ(3-γ)/(γ-2) ≠ 0`, by
Lemma `lemma:intGamma`). -/
theorem gammaIntegrand_integrableOn {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    IntegrableOn (fun s : ℝ => s ^ (1 - γ) * (1 - exp (-s))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_rpow_one_sub_exp h2 h3]
  have : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have : 0 < γ - 2 := by linarith
  positivity

/-- The integrand `s^(1-γ)(1-e^(-s))` is nonnegative for `s ≥ 0`. -/
theorem gammaIntegrand_nonneg {γ s : ℝ} (hs : 0 ≤ s) : 0 ≤ s ^ (1 - γ) * (1 - exp (-s)) := by
  have : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact mul_nonneg (Real.rpow_nonneg hs _) (by linarith)

/-- Lemma `lemma:whaloweight`, Step 4, substitution `s = y c` with
`c = W/S > 0` and upper limit `b = w_max > 0`:
`∫_1^{b} y^(1-γ)(1-e^(-y c)) dy = c^(γ-2) ∫_c^{b c} s^(1-γ)(1-e^(-s)) ds`,
i.e. `I = (W/S)^(γ-2) J`. -/
theorem whaloweight_step4_subst {γ c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∫ y in (1 : ℝ)..b, y ^ (1 - γ) * (1 - exp (-(y * c)))
      = c ^ (γ - 2) * ∫ s in c..b * c, s ^ (1 - γ) * (1 - exp (-s)) := by
  have hcongr : ∀ y ∈ uIcc (1 : ℝ) b, y ^ (1 - γ) * (1 - exp (-(y * c)))
      = c ^ (γ - 1) * ((y * c) ^ (1 - γ) * (1 - exp (-(y * c)))) := by
    intro y hy
    have hy0 : 0 < y := by
      rcases le_total 1 b with h | h
      · rw [uIcc_of_le h] at hy; linarith [hy.1]
      · rw [uIcc_of_ge h] at hy; linarith [hy.1]
    rw [Real.mul_rpow hy0.le hc.le, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_comm (c ^ (γ - 1)), mul_assoc, ← Real.rpow_add hc,
      show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right (fun s => s ^ (1 - γ) * (1 - exp (-s))) hc.ne',
    one_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add hc]
  congr 1; ring

/-- Lemma `lemma:whaloweight`, Step 4, lower tail:
`∫_0^a s^(1-γ)(1-e^(-s)) ds ≤ ∫_0^a s^(2-γ) ds = a^(3-γ)/(3-γ)` (`a ≥ 0`). -/
theorem whaloweight_step4_tail0 {γ a : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..a, s ^ (1 - γ) * (1 - exp (-s)) ≤ a ^ (3 - γ) / (3 - γ) := by
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (1 - γ) * (1 - exp (-s))) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact (gammaIntegrand_integrableOn h2 h3).mono_set Ioc_subset_Ioi_self
  have hint2 : IntervalIntegrable (fun s : ℝ => s ^ (2 - γ)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  calc ∫ s in (0 : ℝ)..a, s ^ (1 - γ) * (1 - exp (-s))
      ≤ ∫ s in (0 : ℝ)..a, s ^ (2 - γ) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo ha hint hint2 fun s hs => ?_
        have hs0 : 0 < s := hs.1
        have h1 : 1 - exp (-s) ≤ s := by have := gfun_nonneg s; unfold gfun at this; linarith
        calc s ^ (1 - γ) * (1 - exp (-s)) ≤ s ^ (1 - γ) * s :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs0.le _)
          _ = s ^ (2 - γ) := by
              rw [← Real.rpow_add_one hs0.ne']; congr 1; ring
    _ = a ^ (3 - γ) / (3 - γ) := by
        rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - γ)),
          show (2 : ℝ) - γ + 1 = 3 - γ by ring, Real.zero_rpow (by linarith), sub_zero]

/-- Lemma `lemma:whaloweight`, Step 4, upper tail:
`∫_b^∞ s^(1-γ)(1-e^(-s)) ds ≤ ∫_b^∞ s^(1-γ) ds = b^(2-γ)/(γ-2)` (`b > 0`). -/
theorem whaloweight_step4_tailInf {γ b : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (hb : 0 < b) :
    ∫ s in Ioi b, s ^ (1 - γ) * (1 - exp (-s)) ≤ b ^ (2 - γ) / (γ - 2) := by
  rw [← heavy_integral_eq h2 hb]
  refine setIntegral_mono_on ((gammaIntegrand_integrableOn h2 h3).mono_set
    (Ioi_subset_Ioi hb.le)) (integrableOn_Ioi_rpow_of_lt (by linarith) hb)
    measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := lt_trans hb hs
  have : 0 < exp (-s) := exp_pos _
  calc s ^ (1 - γ) * (1 - exp (-s)) ≤ s ^ (1 - γ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hs0.le _)
    _ = s ^ (1 - γ) := mul_one _

/-- Lemma `lemma:whaloweight`, Step 4: by Lemma `lemma:intGamma`,
`Γ(3-γ)/(γ-2) - J = ∫_0^a + ∫_b^∞` with `J = ∫_a^b s^(1-γ)(1-e^(-s)) ds`
(`a = W/S`, `b = w_max W/S`, both positive). -/
theorem whaloweight_step4_gamma_sub {γ a b : ℝ} (h2 : 2 < γ) (h3 : γ < 3)
    (ha : 0 < a) (hb : 0 < b) :
    Real.Gamma (3 - γ) / (γ - 2) - ∫ s in a..b, s ^ (1 - γ) * (1 - exp (-s))
      = (∫ s in (0 : ℝ)..a, s ^ (1 - γ) * (1 - exp (-s)))
        + ∫ s in Ioi b, s ^ (1 - γ) * (1 - exp (-s)) := by
  set g : ℝ → ℝ := fun s => s ^ (1 - γ) * (1 - exp (-s)) with hg
  have hI := gammaIntegrand_integrableOn h2 h3
  have hii : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → IntervalIntegrable g volume c d := by
    intro c d hc hd
    rw [intervalIntegrable_iff]
    refine hI.mono_set fun x hx => ?_
    have := hx.1
    exact lt_of_le_of_lt (le_min hc hd) this
  have hsplit := intervalIntegral.integral_interval_add_Ioi hI (hI.mono_set (Ioi_subset_Ioi hb.le))
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hii 0 a le_rfl ha.le)
    (hii a b ha.le hb.le)
  rw [← integral_rpow_one_sub_exp h2 h3]
  show (∫ s in Ioi (0 : ℝ), g s) - (∫ s in a..b, g s) = (∫ s in (0 : ℝ)..a, g s) + ∫ s in Ioi b, g s
  linarith

/-- Lemma `lemma:whaloweight`, Step 4 (as quoted in the proof of
Lemma `lemma:uniform`):
`0 ≤ Γ(3-γ)/(γ-2) - J ≤ a^(3-γ)/(3-γ) + b^(2-γ)/(γ-2)`. -/
theorem whaloweight_step4_gamma_bounds {γ a b : ℝ} (h2 : 2 < γ) (h3 : γ < 3)
    (ha : 0 < a) (hb : 0 < b) :
    0 ≤ Real.Gamma (3 - γ) / (γ - 2) - ∫ s in a..b, s ^ (1 - γ) * (1 - exp (-s)) ∧
    Real.Gamma (3 - γ) / (γ - 2) - ∫ s in a..b, s ^ (1 - γ) * (1 - exp (-s))
      ≤ a ^ (3 - γ) / (3 - γ) + b ^ (2 - γ) / (γ - 2) := by
  rw [whaloweight_step4_gamma_sub h2 h3 ha hb]
  refine ⟨add_nonneg ?_ ?_, add_le_add (whaloweight_step4_tail0 h2 h3 ha.le)
    (whaloweight_step4_tailInf h2 h3 hb)⟩
  · exact intervalIntegral.integral_nonneg ha.le fun s hs => gammaIntegrand_nonneg hs.1
  · exact setIntegral_nonneg measurableSet_Ioi fun s hs =>
      gammaIntegrand_nonneg (le_of_lt (lt_trans hb hs))


/-- The weight function `w(t) = (n/t)^(1/(γ-1))` is nonincreasing on `(0,∞)`. -/
theorem weight_antitone {γ n : ℝ} (hγ : 1 < γ) (hn : 0 ≤ n) :
    AntitoneOn (fun t : ℝ => (n / t) ^ (1 / (γ - 1))) (Ioi 0) := by
  intro s hs t _ hst
  have hρ : 0 ≤ 1 / (γ - 1) := by have : 0 < γ - 1 := by linarith
                                  positivity
  exact Real.rpow_le_rpow (div_nonneg hn (le_of_lt (lt_of_lt_of_le hs hst)))
    (div_le_div_of_nonneg_left hn hs hst) hρ

/-- `w(t) = (n/t)^(1/(γ-1)) ≥ 1` for `0 < t ≤ n`. -/
theorem one_le_weight {γ n t : ℝ} (hγ : 1 < γ) (ht : 0 < t) (htn : t ≤ n) :
    1 ≤ (n / t) ^ (1 / (γ - 1)) := by
  have : 0 < γ - 1 := by linarith
  exact Real.one_le_rpow ((one_le_div ht).mpr htn) (by positivity)

/-- Lemma `lemma:whaloweight`, Step 3: if `F` is nondecreasing on `[1,∞)`
then `t ↦ F(w(t))` is nonincreasing on `[1,n]`. -/
theorem antitoneOn_comp_weight {γ : ℝ} {n : ℕ} (hγ : 1 < γ) {F : ℝ → ℝ}
    (hFm : MonotoneOn F (Ici 1)) :
    AntitoneOn (fun t : ℝ => F (((n : ℝ) / t) ^ (1 / (γ - 1)))) (Icc 1 n) := by
  intro s hs t ht hst
  have hs0 : 0 < s := by linarith [hs.1]
  have ht0 : 0 < t := by linarith [ht.1]
  exact hFm (one_le_weight hγ ht0 ht.2) (one_le_weight hγ hs0 hs.2)
    (weight_antitone hγ (Nat.cast_nonneg n) hs0 ht0 hst)


/-- Lemma `lemma:whalo`, Step 4, assembled: with `a = W/S ≥ 0`,
`x_i = a (n/i)^ρ` and `f(t) = h(a (n/t)^ρ)`,
`G = ∑_{i=1}^n g(x_i) ≤ ∑_{i=1}^n f(i) ≤ f(1) + ∫_1^n f
   ≤ a w_max + (γ-1) n ∫_1^{w_max} h(a y) y^(-γ) dy`,
where `w_max = n^ρ` and `f(1) = h(a w_max) ≤ a w_max`. -/
theorem whalo_step4 {γ a : ℝ} {n : ℕ} (hγ : 1 < γ) (ha : 0 ≤ a) (hn : 1 ≤ n) :
    ∑ i ∈ range n, gfun (a * ((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1)))
      ≤ a * (n : ℝ) ^ (1 / (γ - 1))
        + (γ - 1) * n * ∫ y in (1 : ℝ)..(n : ℝ) ^ (1 / (γ - 1)), hfun (a * y) * y ^ (-γ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- `f` is nonincreasing on `[1,n]`
  have hF : MonotoneOn (fun y : ℝ => hfun (a * y)) (Ici 1) := by
    intro s hs t ht hst
    have hs0 : (0 : ℝ) ≤ s := le_trans zero_le_one hs
    have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one ht
    exact hfun_monotoneOn (mul_nonneg ha hs0) (mul_nonneg ha ht0)
      (mul_le_mul_of_nonneg_left hst ha)
  have hanti := antitoneOn_comp_weight (n := n) hγ hF
  have hsum := sum_le_first_add_integral hn hanti
  have hsub := integral_weight_subst hγ hn1 (fun y => hfun (a * y))
  rw [hsub] at hsum
  have hgf : ∀ i ∈ range n, gfun (a * ((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1)))
      ≤ hfun (a * ((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))) := by
    intro i _
    apply gfun_le_hfun
    exact mul_nonneg ha (Real.rpow_nonneg (by positivity) _)
  have h1 : hfun (a * ((n : ℝ) / 1) ^ (1 / (γ - 1))) ≤ a * (n : ℝ) ^ (1 / (γ - 1)) := by
    rw [div_one]; exact hfun_le_self _
  have := Finset.sum_le_sum hgf
  linarith

/-- Lemma `lemma:whaloweight`, Step 3: for `F` nonnegative and
nondecreasing on `[1,∞)` and `w(t) = (n/t)^ρ` (so `w(i) = w_i`,
`w(1) = w_max`),
`∫_1^n F(w(t)) dt ≤ ∑_{i=1}^n F(w_i) ≤ F(w_max) + ∫_1^n F(w(t)) dt`. -/
theorem whaloweight_step3 {γ : ℝ} {n : ℕ} (hγ : 1 < γ) (hn : 1 ≤ n) {F : ℝ → ℝ}
    (hF0 : ∀ y, 1 ≤ y → 0 ≤ F y) (hFm : MonotoneOn F (Ici 1)) :
    (∫ t in (1 : ℝ)..n, F (((n : ℝ) / t) ^ (1 / (γ - 1))))
        ≤ ∑ i ∈ range n, F (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))) ∧
      ∑ i ∈ range n, F (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1)))
        ≤ F ((n : ℝ) ^ (1 / (γ - 1)))
          + ∫ t in (1 : ℝ)..n, F (((n : ℝ) / t) ^ (1 / (γ - 1))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hanti := antitoneOn_comp_weight (n := n) hγ hFm
  refine ⟨integral_le_sum hn hanti ?_, ?_⟩
  · exact hF0 _ (one_le_weight hγ (by linarith) le_rfl)
  · have := sum_le_first_add_integral hn hanti
    simpa using this

/-- Lemma `lemma:whaloweight`, Step 3, with the change of variables:
`∑_{i=1}^n F(w_i) ≤ F(w_max) + (γ-1) n ∫_1^{w_max} F(y) y^(-γ) dy`,
and `(γ-1) n ∫_1^{w_max} F(y) y^(-γ) dy ≤ ∑_{i=1}^n F(w_i)`. -/
theorem whaloweight_step3_subst {γ : ℝ} {n : ℕ} (hγ : 1 < γ) (hn : 1 ≤ n) {F : ℝ → ℝ}
    (hF0 : ∀ y, 1 ≤ y → 0 ≤ F y) (hFm : MonotoneOn F (Ici 1)) :
    (γ - 1) * n * (∫ y in (1 : ℝ)..(n : ℝ) ^ (1 / (γ - 1)), F y * y ^ (-γ))
        ≤ ∑ i ∈ range n, F (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))) ∧
      ∑ i ∈ range n, F (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1)))
        ≤ F ((n : ℝ) ^ (1 / (γ - 1)))
          + (γ - 1) * n * ∫ y in (1 : ℝ)..(n : ℝ) ^ (1 / (γ - 1)), F y * y ^ (-γ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← integral_weight_subst hγ hn1 F]
  exact whaloweight_step3 hγ hn hF0 hFm

/-! ### Lemma `lemma:whaloweight`, Step 5: the integrals for `E₁` and `E₂` -/

/-- Lemma `lemma:whaloweight`, Step 5, the `E₁` integral: for `c > 0` and
`y₀ = c^(-1/2)` (so `c y₀² = 1`),
`∫_1^∞ y^(1-γ) min(1, c y²) dy ≤ y₀^(2-γ) (1/(4-γ) + 1/(γ-2))`.
The paper splits into the cases `y₀ ≥ 1` and `y₀ < 1`; the statement is
the same in both, and here it is proved uniformly by enlarging the
domain to `(0,∞)`, where the integral equals the right-hand side bound
`∫_0^{y₀} c y^(3-γ) + ∫_{y₀}^∞ y^(1-γ)`. -/
theorem whaloweight_step5_E1_integral {γ c : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (hc : 0 < c) :
    ∫ y in Ioi 1, y ^ (1 - γ) * min 1 (c * y ^ 2)
      ≤ (c ^ (-(1 / 2 : ℝ))) ^ (2 - γ) * (1 / (4 - γ) + 1 / (γ - 2)) := by
  set y0 := c ^ (-(1 / 2 : ℝ)) with hy0_def
  have hy0 : 0 < y0 := Real.rpow_pos_of_pos hc _
  have hcy : c * y0 ^ (2 : ℝ) = 1 := by
    rw [hy0_def, ← Real.rpow_mul hc.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']
  set φ : ℝ → ℝ := fun y => y ^ (1 - γ) * min 1 (c * y ^ 2) with hφ
  have hmeas : Measurable φ := by
    simp only [hφ]
    exact (measurable_id.pow_const _).mul (measurable_const.min
      (measurable_const.mul (measurable_id.pow_const _)))
  have hφ0 : ∀ y, 0 < y → 0 ≤ φ y := fun y hy =>
    mul_nonneg (Real.rpow_nonneg hy.le _) (le_min zero_le_one (by positivity))
  have hb1 : ∀ y, 0 < y → φ y ≤ c * y ^ (3 - γ) := by
    intro y hy
    calc φ y ≤ y ^ (1 - γ) * (c * y ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hy.le _)
      _ = c * (y ^ (1 - γ) * y ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = c * y ^ (3 - γ) := by rw [← Real.rpow_add hy]; congr 2; ring
  have hb2 : ∀ y, 0 < y → φ y ≤ y ^ (1 - γ) := by
    intro y hy
    calc φ y ≤ y ^ (1 - γ) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hy.le _)
      _ = y ^ (1 - γ) := mul_one _
  -- integrability of the dominating functions
  have hg1 : IntervalIntegrable (fun y : ℝ => c * y ^ (3 - γ)) volume 0 y0 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c
  have hg2 : IntegrableOn (fun y : ℝ => y ^ (1 - γ)) (Ioi y0) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hy0
  have hint1 : IntegrableOn φ (Ioc 0 y0) := by
    have hg1' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mp hg1
    refine Integrable.mono hg1' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := hy.1
    rw [Real.norm_of_nonneg (hφ0 y hy'),
      Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hy'.le _))]
    exact hb1 y hy'
  have hint2 : IntegrableOn φ (Ioi y0) := by
    refine Integrable.mono hg2 hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := lt_trans hy0 hy
    rw [Real.norm_of_nonneg (hφ0 y hy'), Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
    exact hb2 y hy'
  have hint1' : IntervalIntegrable φ volume 0 y0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mpr hint1
  have hint0 : IntegrableOn φ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hy0.le]
    exact hint1.union hint2
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hint1' hint2
  have hI1 : ∫ y in (0 : ℝ)..y0, φ y ≤ y0 ^ (2 - γ) / (4 - γ) := by
    calc ∫ y in (0 : ℝ)..y0, φ y ≤ ∫ y in (0 : ℝ)..y0, c * y ^ (3 - γ) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hy0.le hint1' hg1
            fun y hy => hb1 y hy.1
      _ = c * (y0 ^ (4 - γ) / (4 - γ)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 3 - γ)),
            show (3 : ℝ) - γ + 1 = 4 - γ by ring, Real.zero_rpow (by linarith), sub_zero]
      _ = y0 ^ (2 - γ) / (4 - γ) := by
          rw [show (4 : ℝ) - γ = 2 + (2 - γ) by ring, Real.rpow_add hy0, ← mul_div_assoc,
            ← mul_assoc, hcy, one_mul]
  have hI2 : ∫ y in Ioi y0, φ y ≤ y0 ^ (2 - γ) / (γ - 2) := by
    rw [← heavy_integral_eq h2 hy0]
    exact setIntegral_mono_on hint2 hg2 measurableSet_Ioi fun y hy => hb2 y (lt_trans hy0 hy)
  have hmono : ∫ y in Ioi 1, φ y ≤ ∫ y in Ioi 0, φ y := by
    refine setIntegral_mono_set hint0 ?_ (Set.Ioi_subset_Ioi zero_le_one).eventuallyLE
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => hφ0 y hy)
  calc ∫ y in Ioi 1, φ y ≤ ∫ y in Ioi 0, φ y := hmono
    _ = (∫ y in (0 : ℝ)..y0, φ y) + ∫ y in Ioi y0, φ y := hsplit.symm
    _ ≤ y0 ^ (2 - γ) / (4 - γ) + y0 ^ (2 - γ) / (γ - 2) := add_le_add hI1 hI2
    _ = y0 ^ (2 - γ) * (1 / (4 - γ) + 1 / (γ - 2)) := by ring

/-- Lemma `lemma:whaloweight`, Step 5: `y₀^(2-γ) = c^((γ-2)/2)` for
`y₀ = c^(-1/2)`, `c > 0`. -/
theorem whaloweight_step5_y0_pow {γ c : ℝ} (hc : 0 < c) :
    (c ^ (-(1 / 2 : ℝ))) ^ (2 - γ) = c ^ ((γ - 2) / 2) := by
  rw [← Real.rpow_mul hc.le]
  congr 1; ring

/-- Lemma `lemma:whaloweight`, Step 5, the `E₂` integral: with
`T = S/(2w*) > 0` and `w_max ≥ 1`,
`∫_1^{w_max} y^(1-γ) 1[y > T] dy ≤ ∫_T^∞ y^(1-γ) dy = T^(2-γ)/(γ-2)`
(covering the cases `T < 1` and `T ≥ w_max` noted in the paper). -/
theorem whaloweight_step5_E2_integral {γ T wmax : ℝ} (h2 : 2 < γ) (hT : 0 < T)
    (hw : 1 ≤ wmax) :
    ∫ y in (1 : ℝ)..wmax, (Ioi T).indicator (fun y => y ^ (1 - γ)) y
      ≤ T ^ (2 - γ) / (γ - 2) := by
  rw [intervalIntegral.integral_of_le hw, setIntegral_indicator measurableSet_Ioi,
    ← heavy_integral_eq h2 hT]
  refine setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt (by linarith) hT) ?_
    inter_subset_right.eventuallyLE
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun y hy => Real.rpow_nonneg (le_of_lt (lt_trans hT hy)) _)

/-! ### Algebra of `M = Γ(3-γ) S (W/S)^(γ-2)` (Steps 4-5 of
`lemma:whaloweight`, proof of `lemma:uniform`) -/

/-- Lemma `lemma:whaloweight`, Step 4, end: `M = Γ(3-γ) S^(3-γ) W^(γ-2)`
and, with `k = w_max W/S` (so `W = kS/w_max`),
`M = Γ(3-γ) k^(γ-2) S w_max^(2-γ)`. -/
theorem whaloweight_step4_M_eq {γ W S wmax : ℝ} (hW : 0 < W) (hS : 0 < S) (hw : 0 < wmax) :
    Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2)
        = Real.Gamma (3 - γ) * S ^ (3 - γ) * W ^ (γ - 2) ∧
      Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2)
        = Real.Gamma (3 - γ) * (wmax * W / S) ^ (γ - 2) * S * wmax ^ (2 - γ) := by
  constructor
  · have h1 : S ^ (3 - γ) = S / S ^ (γ - 2) := by
      rw [show (3 : ℝ) - γ = 1 - (γ - 2) by ring, Real.rpow_sub hS 1 (γ - 2), Real.rpow_one]
    have : 0 < S ^ (γ - 2) := Real.rpow_pos_of_pos hS _
    rw [Real.div_rpow hW.le hS.le, h1]
    field_simp
  · rw [mul_div_assoc, Real.mul_rpow hw.le (div_pos hW hS).le]
    have : wmax ^ (γ - 2) * wmax ^ (2 - γ) = 1 := by
      rw [← Real.rpow_add hw, show γ - 2 + (2 - γ) = 0 by ring, Real.rpow_zero]
    calc Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2)
        = Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2) * (wmax ^ (γ - 2) * wmax ^ (2 - γ)) := by
          rw [this, mul_one]
      _ = _ := by ring

/-- Lemma `lemma:whaloweight`, Step 4, end: with `k = w_max W/S > 0`,
`w_max^(γ-1) = n` and `n ≤ S`,
`w_max / M = n / (Γ(3-γ) k^(γ-2) S) ≤ 1/(Γ(3-γ) k^(γ-2))`. -/
theorem whaloweight_step4_wmax_div_M {γ W S wmax n : ℝ} (h3 : γ < 3) (hW : 0 < W)
    (hS : 0 < S) (hw : 0 < wmax) (hn : wmax ^ (γ - 1) = n) (hnS : n ≤ S) :
    wmax / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2))
        = n / (Real.Gamma (3 - γ) * (wmax * W / S) ^ (γ - 2) * S) ∧
      n / (Real.Gamma (3 - γ) * (wmax * W / S) ^ (γ - 2) * S)
        ≤ 1 / (Real.Gamma (3 - γ) * (wmax * W / S) ^ (γ - 2)) := by
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hk : 0 < (wmax * W / S) ^ (γ - 2) := Real.rpow_pos_of_pos (by positivity) _
  have hw2 : 0 < wmax ^ (2 - γ) := Real.rpow_pos_of_pos hw _
  constructor
  · rw [(whaloweight_step4_M_eq (γ := γ) hW hS hw).2, ← hn]
    have : wmax ^ (γ - 1) = wmax / wmax ^ (2 - γ) := by
      rw [show γ - 1 = 1 - (2 - γ) by ring, Real.rpow_sub hw 1 (2 - γ), Real.rpow_one]
    rw [this]
    field_simp
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hG hk]

/-- Lemma `lemma:whaloweight`, Step 5, start (and the lower-bound bullet
of the proof of `lemma:uniform`): `W / M = (W/S)^(3-γ) / Γ(3-γ)`. -/
theorem whaloweight_step5_W_div_M {γ W S : ℝ} (hW : 0 < W) (hS : 0 < S) :
    W / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2)) = (W / S) ^ (3 - γ) / Real.Gamma (3 - γ) := by
  have hq : 0 < W / S := div_pos hW hS
  have h1 : (W / S) ^ (3 - γ) = (W / S) / (W / S) ^ (γ - 2) := by
    rw [show (3 : ℝ) - γ = 1 - (γ - 2) by ring, Real.rpow_sub hq 1 (γ - 2), Real.rpow_one]
  have : 0 < (W / S) ^ (γ - 2) := Real.rpow_pos_of_pos hq _
  rw [h1]
  field_simp

/-- Lemma `lemma:whaloweight`, Step 5 (`E₁`): with `p = (γ-2)/2`,
`n (w* W/S²)^p / M = (n/S) (w*/W)^p / Γ(3-γ)`. -/
theorem whaloweight_step5_E1_ratio {γ W S wstar n : ℝ} (hW : 0 < W) (hS : 0 < S)
    (hws : 0 < wstar) :
    n * (wstar * W / S ^ 2) ^ ((γ - 2) / 2) / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2))
      = n / S * (wstar / W) ^ ((γ - 2) / 2) / Real.Gamma (3 - γ) := by
  have hq : (W / S) ^ (γ - 2) = (W ^ 2 / S ^ 2) ^ ((γ - 2) / 2) := by
    rw [← div_pow, ← Real.rpow_two, ← Real.rpow_mul (div_pos hW hS).le]
    congr 1; ring
  have hsplit : wstar * W / S ^ 2 = (wstar / W) * (W ^ 2 / S ^ 2) := by field_simp
  rw [hq, hsplit, Real.mul_rpow (div_pos hws hW).le (by positivity)]
  have : 0 < (W ^ 2 / S ^ 2) ^ ((γ - 2) / 2) := Real.rpow_pos_of_pos (by positivity) _
  field_simp

/-- Lemma `lemma:whaloweight`, Step 5 (`E₁`), and the second bullet of the
proof of `lemma:uniform`: if `n ≤ S` then
`n (w* W/S²)^((γ-2)/2) / M ≤ (w*/W)^((γ-2)/2) / Γ(3-γ)`, and if moreover
`w* ≤ θ W` then this is `≤ θ^((γ-2)/2) / Γ(3-γ)`. -/
theorem whaloweight_step5_E1_ratio_le {γ W S wstar n θ : ℝ} (h2 : 2 < γ) (h3 : γ < 3)
    (hW : 0 < W) (hS : 0 < S) (hws : 0 < wstar) (hnS : n ≤ S) :
    n * (wstar * W / S ^ 2) ^ ((γ - 2) / 2) / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2))
        ≤ (wstar / W) ^ ((γ - 2) / 2) / Real.Gamma (3 - γ) ∧
      (wstar ≤ θ * W →
        (wstar / W) ^ ((γ - 2) / 2) / Real.Gamma (3 - γ) ≤ θ ^ ((γ - 2) / 2) / Real.Gamma (3 - γ)) := by
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨?_, fun hθ => ?_⟩
  · rw [whaloweight_step5_E1_ratio hW hS hws]
    have hr : 0 ≤ (wstar / W) ^ ((γ - 2) / 2) := Real.rpow_nonneg (div_pos hws hW).le _
    have hnS' : n / S ≤ 1 := (div_le_one hS).mpr hnS
    apply div_le_div_of_nonneg_right _ hG.le
    calc n / S * (wstar / W) ^ ((γ - 2) / 2) ≤ 1 * (wstar / W) ^ ((γ - 2) / 2) :=
          mul_le_mul_of_nonneg_right hnS' hr
      _ = _ := one_mul _
  · apply div_le_div_of_nonneg_right _ hG.le
    exact Real.rpow_le_rpow (div_pos hws hW).le ((div_le_iff₀ hW).mpr hθ) (by linarith)

/-- Lemma `lemma:whaloweight`, Step 5 (`E₂`): with `T = S/(2w*)`,
`(γ-1) n T^(2-γ)/(γ-2) = (γ-1)/(γ-2) · n (2w*/S)^(γ-2)`. -/
theorem whaloweight_step5_E2_eq {γ S wstar n : ℝ} (hS : 0 < S) (hws : 0 < wstar) :
    (γ - 1) * n * ((S / (2 * wstar)) ^ (2 - γ) / (γ - 2))
      = (γ - 1) / (γ - 2) * n * (2 * wstar / S) ^ (γ - 2) := by
  rw [show (2 : ℝ) - γ = -(γ - 2) by ring, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), inv_div]
  ring

/-- Lemma `lemma:whaloweight`, Step 5 (`E₂`):
`n (2w*/S)^(γ-2) / M = (n/S) · 2^(γ-2)/Γ(3-γ) · (w*/W)^(γ-2)`. -/
theorem whaloweight_step5_E2_ratio {γ W S wstar n : ℝ} (hW : 0 < W) (hS : 0 < S)
    (hws : 0 < wstar) :
    n * (2 * wstar / S) ^ (γ - 2) / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2))
      = n / S * (2 : ℝ) ^ (γ - 2) / Real.Gamma (3 - γ) * (wstar / W) ^ (γ - 2) := by
  have hsplit : 2 * wstar / S = 2 * (wstar / W) * (W / S) := by field_simp
  rw [hsplit, Real.mul_rpow (by positivity) (div_pos hW hS).le,
    Real.mul_rpow (by norm_num) (div_pos hws hW).le]
  have : 0 < (W / S) ^ (γ - 2) := Real.rpow_pos_of_pos (div_pos hW hS) _
  field_simp

/-! ### Proof of Lemma `lemma:uniform`: the bullets -/

/-- Proof of `lemma:uniform`, upper-bound bullet:
`w_max / M = (1/Γ(3-γ)) (w_max/S)(S/W)^(γ-2)` and
`(w_max/S)(S/W)^(γ-2) = (w_max^(γ-1)/S)(S/(w_max W))^(γ-2)`. -/
theorem uniform_wmax_div_M_eq {γ W S wmax : ℝ} (hW : 0 < W) (hS : 0 < S) (hw : 0 < wmax) :
    wmax / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2))
        = 1 / Real.Gamma (3 - γ) * (wmax / S * (S / W) ^ (γ - 2)) ∧
      wmax / S * (S / W) ^ (γ - 2) = wmax ^ (γ - 1) / S * (S / (wmax * W)) ^ (γ - 2) := by
  constructor
  · rw [← inv_div W S, Real.inv_rpow (div_pos hW hS).le]
    have : 0 < (W / S) ^ (γ - 2) := Real.rpow_pos_of_pos (div_pos hW hS) _
    by_cases hG : Real.Gamma (3 - γ) = 0
    · simp [hG]
    · field_simp
  · rw [show S / (wmax * W) = (S / W) / wmax by field_simp,
      Real.div_rpow (div_pos hS hW).le hw.le,
      show γ - 1 = 1 + (γ - 2) by ring, Real.rpow_add hw, Real.rpow_one]
    have : 0 < wmax ^ (γ - 2) := Real.rpow_pos_of_pos hw _
    field_simp

/-- Proof of `lemma:uniform`, upper-bound bullet: if `w_max^(γ-1) ≤ S`
and `S/(w_max W) ≤ θ` then `(w_max/S)(S/W)^(γ-2) ≤ θ^(γ-2)`. -/
theorem uniform_wmax_term_le {γ W S wmax θ : ℝ} (h2 : 2 < γ) (hW : 0 < W) (hS : 0 < S)
    (hw : 0 < wmax) (hwS : wmax ^ (γ - 1) ≤ S) (hθ : S / (wmax * W) ≤ θ) :
    wmax / S * (S / W) ^ (γ - 2) ≤ θ ^ (γ - 2) := by
  rw [(uniform_wmax_div_M_eq (γ := γ) hW hS hw).2]
  have h1 : wmax ^ (γ - 1) / S ≤ 1 := (div_le_one hS).mpr hwS
  have h0 : 0 ≤ wmax ^ (γ - 1) / S := div_nonneg (Real.rpow_nonneg hw.le _) hS.le
  have hb : (S / (wmax * W)) ^ (γ - 2) ≤ θ ^ (γ - 2) :=
    Real.rpow_le_rpow (by positivity) hθ (by linarith)
  have hb0 : 0 ≤ (S / (wmax * W)) ^ (γ - 2) := Real.rpow_nonneg (by positivity) _
  calc wmax ^ (γ - 1) / S * (S / (wmax * W)) ^ (γ - 2)
      ≤ 1 * (S / (wmax * W)) ^ (γ - 2) := mul_le_mul_of_nonneg_right h1 hb0
    _ ≤ θ ^ (γ - 2) := by rw [one_mul]; exact hb

/-- Proof of `lemma:uniform`, upper-bound bullet (`E₂` term): if
`0 ≤ n ≤ S`, `w* ≤ θ W` and `θ ≥ 0`, then
`n (2w*/S)^(γ-2) / M ≤ (2θ)^(γ-2) / Γ(3-γ)`. -/
theorem uniform_E2_term_le {γ W S wstar n θ : ℝ} (h2 : 2 < γ) (h3 : γ < 3)
    (hW : 0 < W) (hS : 0 < S) (hws : 0 < wstar) (hn : 0 ≤ n) (hnS : n ≤ S)
    (hθ : wstar ≤ θ * W) :
    n * (2 * wstar / S) ^ (γ - 2) / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2))
      ≤ (2 * θ) ^ (γ - 2) / Real.Gamma (3 - γ) := by
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  rw [whaloweight_step5_E2_ratio hW hS hws]
  have hθ0 : 0 ≤ θ := by
    by_contra h
    have : θ * W < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) hW
    linarith
  have hr : (wstar / W) ^ (γ - 2) ≤ θ ^ (γ - 2) :=
    Real.rpow_le_rpow (div_pos hws hW).le ((div_le_iff₀ hW).mpr hθ) (by linarith)
  have hr0 : 0 ≤ (wstar / W) ^ (γ - 2) := Real.rpow_nonneg (div_pos hws hW).le _
  have h2p : 0 ≤ (2 : ℝ) ^ (γ - 2) := Real.rpow_nonneg (by norm_num) _
  have hnS' : n / S ≤ 1 := (div_le_one hS).mpr hnS
  have hnS0 : 0 ≤ n / S := div_nonneg hn hS.le
  rw [Real.mul_rpow (by norm_num) hθ0]
  calc n / S * 2 ^ (γ - 2) / Real.Gamma (3 - γ) * (wstar / W) ^ (γ - 2)
      = (n / S) * (2 ^ (γ - 2) * (wstar / W) ^ (γ - 2)) / Real.Gamma (3 - γ) := by ring
    _ ≤ 1 * (2 ^ (γ - 2) * θ ^ (γ - 2)) / Real.Gamma (3 - γ) := by
        apply div_le_div_of_nonneg_right _ hG.le
        exact mul_le_mul hnS' (mul_le_mul_of_nonneg_left hr h2p)
          (mul_nonneg h2p hr0) zero_le_one
    _ = _ := by ring

/-- Proof of `lemma:uniform`, main-term bullet, from `eqn:S-sharp`: if
`(γ-1)/(γ-2)·n - (γ-1)/(γ-2)·w_max ≤ S ≤ (γ-1)/(γ-2)·n` and `0 < n ≤ S`,
then `|(γ-1)n/((γ-2)S) - 1| ≤ C · w_max/n` with `C = (γ-1)/(γ-2)`
(only the lower half of `eqn:S-sharp` with `S ≤ (γ-1)n/(γ-2)` is used;
`n ≤ S` holds for every `n` since all weights are `≥ 1`). -/
theorem uniform_S_sharp {γ S n wmax : ℝ} (h2 : 2 < γ) (hn : 0 < n) (hnS : n ≤ S)
    (hlo : (γ - 1) / (γ - 2) * n - (γ - 1) / (γ - 2) * wmax ≤ S)
    (hhi : S ≤ (γ - 1) / (γ - 2) * n) :
    |(γ - 1) * n / ((γ - 2) * S) - 1| ≤ (γ - 1) / (γ - 2) * (wmax / n) := by
  have hS : 0 < S := lt_of_lt_of_le hn hnS
  have hg : 0 < γ - 2 := by linarith
  set A := (γ - 1) / (γ - 2) with hA
  have hA0 : 0 < A := by rw [hA]; apply div_pos <;> linarith
  have heq : (γ - 1) * n / ((γ - 2) * S) - 1 = (A * n - S) / S := by
    rw [hA]; field_simp
  rw [heq, abs_of_nonneg (div_nonneg (by linarith) hS.le)]
  have hwm : 0 ≤ A * wmax := by linarith
  calc (A * n - S) / S ≤ A * wmax / S := div_le_div_of_nonneg_right (by linarith) hS.le
    _ ≤ A * wmax / n := div_le_div_of_nonneg_left hwm hn hnS
    _ = A * (wmax / n) := by ring

/-- Proof of `lemma:uniform`, main-term bullet: with `D = Γ(3-γ)/(γ-2) - J ≥ 0`
and `0 < n ≤ S`, the ratio `(γ-1) n (W/S)^(γ-2) J / M` differs from `1` by
at most `|(γ-1)n/((γ-2)S) - 1| + (γ-1)/Γ(3-γ) · D`. -/
theorem uniform_main_term {γ W S n J : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (hW : 0 < W)
    (hS : 0 < S) (hn : 0 ≤ n) (hnS : n ≤ S)
    (hD : 0 ≤ Real.Gamma (3 - γ) / (γ - 2) - J) :
    |(γ - 1) * n * (W / S) ^ (γ - 2) * J / (Real.Gamma (3 - γ) * S * (W / S) ^ (γ - 2)) - 1|
      ≤ |(γ - 1) * n / ((γ - 2) * S) - 1|
        + (γ - 1) / Real.Gamma (3 - γ) * (Real.Gamma (3 - γ) / (γ - 2) - J) := by
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hq : 0 < (W / S) ^ (γ - 2) := Real.rpow_pos_of_pos (div_pos hW hS) _
  have hg : 0 < γ - 2 := by linarith
  set G := Real.Gamma (3 - γ)
  set D := G / (γ - 2) - J with hD_def
  set r := (γ - 1) * n / S with hr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) hn) hS.le
  have hr1 : r ≤ γ - 1 := by
    rw [hr, div_le_iff₀ hS]; nlinarith
  have hQ : (γ - 1) * n * (W / S) ^ (γ - 2) * J / (G * S * (W / S) ^ (γ - 2)) - 1
      = (r / (γ - 2) - 1) - r * D / G := by
    rw [hr, hD_def]; field_simp; ring
  have hR : (γ - 1) * n / ((γ - 2) * S) = r / (γ - 2) := by
    rw [hr]; field_simp
  rw [hQ, hR]
  have hrD : r * D / G ≤ (γ - 1) / G * D :=
    calc r * D / G ≤ (γ - 1) * D / G :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr1 hD) hG.le
      _ = (γ - 1) / G * D := by ring
  have hrD0 : 0 ≤ r * D / G := div_nonneg (mul_nonneg hr0 hD) hG.le
  calc |r / (γ - 2) - 1 - r * D / G| ≤ |r / (γ - 2) - 1| + |r * D / G| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hrD0]; linarith

end HaloSteps

end ChungLuShells
