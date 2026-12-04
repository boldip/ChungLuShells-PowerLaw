/-
  Elementary (deterministic) steps of the appendix proofs of Theorems
  `thm:central-halo-size` and `thm:central-halo-weight`, of Lemma
  `lem:distance-upper`, and of the main-text proof of Theorem
  `thm:harmonic-centrality-expected`.

  Notation as in the paper: `2 < γ < 3`, `ρ = 1/(γ-1)`,
  `w_i = (n/i)^ρ`, `S = ∑ w_i`, `p_ij = min(w_i w_j/S, 1) ≤ w_i w_j/S`,
  `h_n = ⌊x_n²⌋`, `s_max` the exhaustion index.

  Exponent identities already proved in `CentralHalo.lean` are not
  repeated here:
  * `central_halo_size_exponent` (Chebyshev exponent of
    `thm:central-halo-size`, also the exponent `1 - (γ-2)²/2 - (5-γ)/4`
    of the `R^(w)` step of `thm:central-halo-weight`);
  * `central_halo_weight_exponent` (the `Y^(w)` exponent of
    `thm:central-halo-weight`);
  * `certified_halo_weight_var_exponent` (the variance/mean exponent of
    the concentration step of `thm:central-halo-weight`);
  * `central_halo_tail_sum_exponent` (the exponent of `∑_{i>h_n} w_i²`).
-/
import Mathlib
import ChungLuShells.Concentration
import ChungLuShells.Sandwich

open Finset Real

namespace ChungLuShells

/-! ## Proof of Theorem `thm:central-halo-size` -/

/-- Proof of Theorem `thm:central-halo-size`, the term `A`:
`3-γ < (4-γ)/2` because `γ > 2`, and the resulting exponent of
`(h_n - i_max)/W(C̄_n)` is `(3-γ) - (4-γ)/2 = (2-γ)/2 < 0`. -/
theorem halo_size_termA_exponent {γ : ℝ} (h2 : 2 < γ) :
    3 - γ < (4 - γ) / 2 ∧ (3 - γ) - (4 - γ) / 2 = (2 - γ) / 2 ∧
      (2 - γ) / 2 < 0 := by
  refine ⟨by linarith, by ring, by linarith⟩

/-- Proof of Theorem `thm:central-halo-size`, the term `B`:
concentration: for independent indicators with probabilities
`p_i ∈ [0,1]`, `Var(B) = ∑ p_i(1-p_i) ≤ ∑ p_i = E[B]`.  (The
inequality holds for all real `p_i`, since `p - p(1-p) = p² ≥ 0`; no
hypothesis on `p_i` is needed.) -/
theorem halo_size_termB_var_le {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    ∑ i ∈ s, p i * (1 - p i) ≤ ∑ i ∈ s, p i := by
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (p i)]

/-- Proof of Theorem `thm:central-halo-size`, the term `R`: for a fixed
`j`, `∑_{i≠j} p_ij ≤ (w_j/S) ∑_{i≠j} w_i ≤ w_j`, from
`p_ij ≤ w_i w_j/S`, `w_j ≥ 0`, `S > 0` and `∑_{i≠j} w_i ≤ S`. -/
theorem halo_size_termR_inner {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → ι → ℝ) (w : ι → ℝ) (S : ℝ) (j : ι) (hS : 0 < S)
    (hwj : 0 ≤ w j) (hp : ∀ i ∈ s.erase j, p i j ≤ w i * w j / S)
    (hsum : ∑ i ∈ s.erase j, w i ≤ S) :
    ∑ i ∈ s.erase j, p i j ≤ w j / S * ∑ i ∈ s.erase j, w i ∧
      ∑ i ∈ s.erase j, p i j ≤ w j := by
  have h1 : ∑ i ∈ s.erase j, p i j ≤ w j / S * ∑ i ∈ s.erase j, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have := hp i hi
    calc p i j ≤ w i * w j / S := this
      _ = w j / S * w i := by ring
  refine ⟨h1, h1.trans ?_⟩
  calc w j / S * ∑ i ∈ s.erase j, w i ≤ w j / S * S :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hwj hS.le)
    _ = w j := by field_simp

/-- Proof of Theorem `thm:central-halo-size`, the term `R`, double-sum
form: with `π_j = P[j ∈ D_n] ≥ 0`,
`∑_j π_j ∑_{i≠j} p_ij ≤ ∑_j π_j w_j` (which is `E[∑_{j∈D_n} w_j]`). -/
theorem halo_size_termR_double {ι : Type*} [DecidableEq ι] (J s : Finset ι)
    (p : ι → ι → ℝ) (w pr : ι → ℝ) (S : ℝ) (hS : 0 < S)
    (hw : ∀ j ∈ J, 0 ≤ w j) (hpr : ∀ j ∈ J, 0 ≤ pr j)
    (hp : ∀ j ∈ J, ∀ i ∈ s.erase j, p i j ≤ w i * w j / S)
    (hsum : ∀ j ∈ J, ∑ i ∈ s.erase j, w i ≤ S) :
    ∑ j ∈ J, pr j * ∑ i ∈ s.erase j, p i j ≤ ∑ j ∈ J, pr j * w j := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left
    (halo_size_termR_inner s p w S j hS (hw j hj) (hp j hj) (hsum j hj)).2 (hpr j hj)

/-- Proof of Theorem `thm:central-halo-size`, the term `R`, last step:
`(4-γ)/2 - (5-γ)/4 = (3-γ)/4 > 0`, so `O(n^((5-γ)/4)) = o(W(C̄_n))`. -/
theorem halo_size_termR_exponent {γ : ℝ} (h3 : γ < 3) :
    (4 - γ) / 2 - (5 - γ) / 4 = (3 - γ) / 4 ∧ 0 < (3 - γ) / 4 := by
  refine ⟨by ring, by linarith⟩

/-! ## Proof of Theorem `thm:central-halo-weight` -/

/-- Proof of Theorem `thm:central-halo-weight`, concentration of
`W(∂C̄_n)`: the weights decrease, so `w_i ≤ w_{h+1}` for `i ≥ h+1`:
`(n/i)^ρ ≤ (n/(h+1))^ρ` for `ρ ≥ 0`, `n ≥ 0`, `0 < h+1 ≤ i`. -/
theorem weight_le_of_index_ge {n ρ a i : ℝ} (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (ha : 0 < a) (hai : a ≤ i) :
    (n / i) ^ ρ ≤ (n / a) ^ ρ :=
  Real.rpow_le_rpow (div_nonneg hn (ha.le.trans hai))
    (div_le_div_of_nonneg_left hn ha hai) hρ

/-- Proof of Theorem `thm:central-halo-weight`, concentration of
`W(∂C̄_n)`, the variance display:
`∑_{i>h} w_i² p_i(1-p_i) ≤ w_{h+1} ∑_{i>h} w_i p_i ≤ w_{h+1} E[W(∂C̄_n)]`,
with `w_i = (n/i)^ρ` and `b = w_{h+1} = (n/(h+1))^ρ`.  Here `s` is the
index set `i > h` and `t ⊇ s` the index set `i > i_max` of
`E[W(∂C̄_n)] = ∑_{i∈t} w_i p_i` (all terms nonnegative).  Reuses
`step_variance_le`. -/
theorem halo_weight_variance_le (s t : Finset ℕ) (p : ℕ → ℝ) (n ρ : ℝ) (h : ℕ)
    (hn : 0 ≤ n) (hρ : 0 ≤ ρ) (hs : ∀ i ∈ s, h + 1 ≤ i) (hst : s ⊆ t)
    (hp0 : ∀ i ∈ t, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    ∑ i ∈ s, ((n / i) ^ ρ) ^ 2 * (p i * (1 - p i))
        ≤ (n / (h + 1 : ℕ)) ^ ρ * ∑ i ∈ s, (n / i) ^ ρ * p i ∧
      (n / (h + 1 : ℕ)) ^ ρ * ∑ i ∈ s, (n / i) ^ ρ * p i
        ≤ (n / (h + 1 : ℕ)) ^ ρ * ∑ i ∈ t, (n / i) ^ ρ * p i := by
  have hb : 0 ≤ (n / (h + 1 : ℕ)) ^ ρ := by positivity
  constructor
  · apply step_variance_le s (fun i => (n / i) ^ ρ) p
    · intro i _; positivity
    · intro i hi
      have hi' : ((h + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hs i hi
      exact weight_le_of_index_ge hn hρ (by positivity) hi'
    · intro i hi; exact hp0 i (hst hi)
    · exact hp1
  · apply mul_le_mul_of_nonneg_left _ hb
    apply Finset.sum_le_sum_of_subset_of_nonneg hst
    intro i hi _
    exact mul_nonneg (by positivity) (hp0 i hi)

/-- Proof of Theorem `thm:central-halo-weight`, concentration of
`W(∂C̄_n)`: the exponent of `w_{h_n+1}`.  If `h = n^(3-γ)` then
`(n/h)^(1/(γ-1)) = n^((γ-2)/(γ-1))`; combined with
`weight_le_of_index_ge` (`w_{h+1} ≤ (n/h)^ρ`) this gives
`w_{h_n+1} = O(n^((γ-2)/(γ-1)))`.  The subsequent variance/mean exponent
is `certified_halo_weight_var_exponent` in `CentralHalo.lean`. -/
theorem halo_weight_whn_exponent {n γ : ℝ} (hn : 0 < n) (h1 : 1 < γ) :
    (n / n ^ (3 - γ)) ^ (1 / (γ - 1)) = n ^ ((γ - 2) / (γ - 1)) := by
  have hg : γ - 1 ≠ 0 := by linarith
  have hq : n / n ^ (3 - γ) = n ^ (1 - (3 - γ)) := by
    rw [Real.rpow_sub hn 1 (3 - γ), Real.rpow_one]
  rw [hq, ← Real.rpow_mul hn.le]
  congr 1
  field_simp
  ring

/-- Proof of Theorem `thm:central-halo-weight`, the correction `R^(w)`,
integral comparison of the tail sum (antitone sum vs integral):
for `ρ' > 1` and naturals `1 ≤ h ≤ n`,
`∑_{i=h+1}^n i^(-ρ') ≤ h^(1-ρ')/(ρ'-1)`. -/
theorem tail_sum_rpow_le {r : ℝ} (hr : 1 < r) {h n : ℕ} (hh : 1 ≤ h) (hhn : h ≤ n) :
    ∑ i ∈ Finset.Ioc h n, (i : ℝ) ^ (-r) ≤ (h : ℝ) ^ (1 - r) / (r - 1) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < h := by linarith
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-r)) (Set.Icc (h : ℝ) (n : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hsum := AntitoneOn.sum_le_integral_Ico hhn hanti
  have hreidx : ∑ i ∈ Finset.Ioc h n, (i : ℝ) ^ (-r)
      = ∑ i ∈ Finset.Ico h n, ((i + 1 : ℕ) : ℝ) ^ (-r) := by
    rw [← Finset.sum_Ico_add_right_sub_eq (c := 1)]
    · apply Finset.sum_congr
      · ext i; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      · intro i hi; simp only [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel (by omega)]
  rw [hreidx]
  refine hsum.trans ?_
  have h0 : (0 : ℝ) ∉ Set.uIcc (h : ℝ) (n : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hhn)]
    intro hm; linarith [hm.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (-(r - 1)) := by positivity
  have hne : -r + 1 = -(r - 1) := by ring
  have hpos : 0 < r - 1 := by linarith
  rw [show (1 - r) = -r + 1 by ring, hne, div_neg, ← neg_div]
  rw [div_le_div_iff_of_pos_right hpos]
  linarith

/-- Proof of Theorem `thm:central-halo-weight`, the constant of the tail
sum: for `1 < γ < 3`, `ρ' = 2/(γ-1) > 1` and `1/(ρ'-1) = (γ-1)/(3-γ)`;
moreover `1 - ρ' = -(3-γ)/(γ-1)`. -/
theorem tail_sum_constant {γ : ℝ} (h1 : 1 < γ) (h3 : γ < 3) :
    1 < 2 / (γ - 1) ∧ 1 / (2 / (γ - 1) - 1) = (γ - 1) / (3 - γ) ∧
      1 - 2 / (γ - 1) = -((3 - γ) / (γ - 1)) := by
  have hg : 0 < γ - 1 := by linarith
  have h3' : (3:ℝ) - γ ≠ 0 := by linarith
  refine ⟨by rw [lt_div_iff₀ hg]; linarith, ?_, ?_⟩
  · have : 2 / (γ - 1) - 1 = (3 - γ) / (γ - 1) := by field_simp; ring
    rw [this, one_div_div]
  · field_simp; ring

/-- Proof of Theorem `thm:central-halo-weight`, the correction `R^(w)`,
the tail sum (upper bound of the displayed asymptotics):
for `1 < γ < 3` and naturals `1 ≤ h ≤ n`, with `w_i = (n/i)^(1/(γ-1))`,
`∑_{i=h+1}^n w_i² ≤ (γ-1)/(3-γ) · n^(2/(γ-1)) · h^(-(3-γ)/(γ-1))`. -/
theorem tail_sum_weights_sq_le {γ : ℝ} (h1 : 1 < γ) (h3 : γ < 3) {h n : ℕ}
    (hh : 1 ≤ h) (hhn : h ≤ n) :
    ∑ i ∈ Finset.Ioc h n, (((n : ℝ) / i) ^ (1 / (γ - 1))) ^ 2
      ≤ (γ - 1) / (3 - γ) * (n : ℝ) ^ (2 / (γ - 1))
          * (h : ℝ) ^ (-((3 - γ) / (γ - 1))) := by
  obtain ⟨hr, hc, he⟩ := tail_sum_constant h1 h3
  have hT := tail_sum_rpow_le hr hh hhn
  have hrw : ∀ i ∈ Finset.Ioc h n, (((n : ℝ) / i) ^ (1 / (γ - 1))) ^ 2
      = (n : ℝ) ^ (2 / (γ - 1)) * (i : ℝ) ^ (-(2 / (γ - 1))) := by
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      div_eq_mul_inv]
    congr 2 <;> push_cast <;> ring_nf
  rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, he.symm]
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (2 / (γ - 1)) := by positivity
  calc (n : ℝ) ^ (2 / (γ - 1)) * ∑ i ∈ Finset.Ioc h n, (i : ℝ) ^ (-(2 / (γ - 1)))
      ≤ (n : ℝ) ^ (2 / (γ - 1)) * ((h : ℝ) ^ (1 - 2 / (γ - 1)) / (2 / (γ - 1) - 1)) :=
        mul_le_mul_of_nonneg_left hT hnn
    _ = (γ - 1) / (3 - γ) * (n : ℝ) ^ (2 / (γ - 1)) * (h : ℝ) ^ (1 - 2 / (γ - 1)) := by
        rw [← hc]; ring

/-- Proof of Theorem `thm:central-halo-weight`, the correction `R^(w)`,
the bound on `E[Y^(w)_n]`: with `π_j = P[j ∈ D_n] ≥ 0`, `w ≥ 0`, `S > 0`
and `p_ij ≤ w_i w_j/S`,
`∑_j ∑_{i∈I, i≠j} w_i π_j p_ij ≤ (1/S)(∑_{i∈I} w_i²)(∑_j π_j w_j)`. -/
theorem halo_weight_Yw_le {ι : Type*} [DecidableEq ι] (J I : Finset ι)
    (p : ι → ι → ℝ) (w pr : ι → ℝ) (S : ℝ) (hS : 0 < S)
    (hwI : ∀ i ∈ I, 0 ≤ w i) (hwJ : ∀ j ∈ J, 0 ≤ w j) (hpr : ∀ j ∈ J, 0 ≤ pr j)
    (hp : ∀ j ∈ J, ∀ i ∈ I.erase j, p i j ≤ w i * w j / S) :
    ∑ j ∈ J, ∑ i ∈ I.erase j, w i * pr j * p i j
      ≤ 1 / S * (∑ i ∈ I, w i ^ 2) * ∑ j ∈ J, pr j * w j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hc : 0 ≤ pr j * w j / S := div_nonneg (mul_nonneg (hpr j hj) (hwJ j hj)) hS.le
  calc ∑ i ∈ I.erase j, w i * pr j * p i j
      ≤ ∑ i ∈ I.erase j, pr j * w j / S * w i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hwi : 0 ≤ w i := hwI i (Finset.mem_of_mem_erase hi)
        calc w i * pr j * p i j ≤ w i * pr j * (w i * w j / S) :=
              mul_le_mul_of_nonneg_left (hp j hj i hi) (mul_nonneg hwi (hpr j hj))
          _ = pr j * w j / S * w i ^ 2 := by ring
    _ = pr j * w j / S * ∑ i ∈ I.erase j, w i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ pr j * w j / S * ∑ i ∈ I, w i ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => sq_nonneg _)
    _ = 1 / S * (∑ i ∈ I, w i ^ 2) * (pr j * w j) := by ring

/-! ## Proof of Theorem `thm:harmonic-centrality-expected` -/

/-- Proof of Theorem `thm:harmonic-centrality-expected`, choice of `ε'`
("Choosing `ε'` so small that ..."): for `0 < ε ≤ 1` and
`0 < ε' ≤ ε/8`, we have `ε' < 1/4`, `(1+2ε')⁻¹ ≥ 1-ε/2` and
`(1-2ε')⁻¹ ≤ 1+ε/2`. -/
theorem harm_eps_choice {ε ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε'0 : 0 < ε')
    (hε' : ε' ≤ ε / 8) :
    ε' < 1 / 4 ∧ 1 - ε / 2 ≤ 1 / (1 + 2 * ε') ∧ 1 / (1 - 2 * ε') ≤ 1 + ε / 2 := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- Proof of Theorem `thm:harmonic-centrality-expected`, bulk vertices:
the distance sandwich.  With `M = s_max`, if `s+1 ≤ ε' M` ("since `s` is
fixed, for `n` large"), `(1-ε')M < t ≤ (1+ε')M` and
`t - s ≤ d ≤ t + s + 1`, then `(1-2ε')M ≤ d ≤ (1+2ε')M`. -/
theorem harm_bulk_sandwich {s t d M ε' : ℝ} (hs : s + 1 ≤ ε' * M)
    (ht1 : (1 - ε') * M < t) (ht2 : t ≤ (1 + ε') * M)
    (hd1 : t - s ≤ d) (hd2 : d ≤ t + s + 1) :
    (1 - 2 * ε') * M ≤ d ∧ d ≤ (1 + 2 * ε') * M := by
  constructor <;> nlinarith

/-- Proof of Theorem `thm:harmonic-centrality-expected`, far vertices:
if `s ≤ ε' M`, `t > (1+ε')M` and `d ≥ t - s` (inequality
`eqn:shell-lipschitz`), then `d > M = s_max`. -/
theorem harm_far_dist {s t d M ε' : ℝ} (hs : s ≤ ε' * M) (ht : (1 + ε') * M < t)
    (hd : t - s ≤ d) : M < d := by
  nlinarith

/-- Proof of Theorem `thm:harmonic-centrality-expected`, the generic
upper bound used for the three classes: if every distance satisfies
`d_u ≥ a > 0`, then `∑ 1/d_u ≤ N/a` (`a = 1` for the inner vertices,
`a = s_max` for the far vertices, `a = (1-2ε')s_max` for the bulk). -/
theorem sum_inv_le_card_div {ι : Type*} (s : Finset ι) (d : ι → ℝ) {a : ℝ}
    (ha : 0 < a) (hd : ∀ u ∈ s, a ≤ d u) :
    ∑ u ∈ s, 1 / d u ≤ s.card / a := by
  have : ∑ u ∈ s, 1 / d u ≤ ∑ _u ∈ s, 1 / a := by
    apply Finset.sum_le_sum
    intro u hu
    exact one_div_le_one_div_of_le ha (hd u hu)
  simpa [div_eq_mul_inv] using this

/-- Proof of Theorem `thm:harmonic-centrality-expected`, bulk
contribution: for `N` vertices with `0 < a ≤ d_u ≤ b`,
`N/b ≤ ∑ 1/d_u ≤ N/a`. -/
theorem harm_bulk_contribution {ι : Type*} (s : Finset ι) (d : ι → ℝ) {a b : ℝ}
    (ha : 0 < a) (hda : ∀ u ∈ s, a ≤ d u) (hdb : ∀ u ∈ s, d u ≤ b) :
    (s.card : ℝ) / b ≤ ∑ u ∈ s, 1 / d u ∧ ∑ u ∈ s, 1 / d u ≤ s.card / a := by
  refine ⟨?_, sum_inv_le_card_div s d ha hda⟩
  have : ∑ _u ∈ s, 1 / b ≤ ∑ u ∈ s, 1 / d u := by
    apply Finset.sum_le_sum
    intro u hu
    exact one_div_le_one_div_of_le (ha.trans_le (hda u hu)) (hdb u hu)
  simpa [div_eq_mul_inv] using this

/-- Proof of Theorem `thm:harmonic-centrality-expected`, "Summing the
three contributions": with `K = ζn/s_max > 0`, if
`K((1+a)/(1+2ε') - b) ≤ H ≤ K((1+c)/(1-2ε') + e)` where the `o(1)`
terms satisfy `a ≥ -η`, `b ≤ η`, `c ≤ η`, `e ≤ η` with
`0 ≤ η ≤ ε/8`, and `0 < ε ≤ 1`, `0 < ε' ≤ ε/8`, then
`(1-ε)K ≤ H ≤ (1+ε)K`. -/
theorem harm_final_combination {K H a b c e η ε ε' : ℝ} (hK : 0 < K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε'0 : 0 < ε') (hε' : ε' ≤ ε / 8)
    (hη0 : 0 ≤ η) (hη : η ≤ ε / 8)
    (ha : -η ≤ a) (hb : b ≤ η) (hc : c ≤ η) (he : e ≤ η)
    (hlow : K * ((1 + a) / (1 + 2 * ε') - b) ≤ H)
    (hup : H ≤ K * ((1 + c) / (1 - 2 * ε') + e)) :
    (1 - ε) * K ≤ H ∧ H ≤ (1 + ε) * K := by
  obtain ⟨_, hl, hu⟩ := harm_eps_choice hε0 hε1 hε'0 hε'
  have hp : 0 < 1 + 2 * ε' := by linarith
  have hm : 0 < 1 - 2 * ε' := by linarith
  constructor
  · -- (1+a)/(1+2ε') ≥ (1-η)(1-ε/2) ≥ 1 - ε/2 - η
    have h1 : (1 - η) * (1 / (1 + 2 * ε')) ≤ (1 + a) / (1 + 2 * ε') := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    have h2 : (1 - η) * (1 - ε / 2) ≤ (1 - η) * (1 / (1 + 2 * ε')) :=
      mul_le_mul_of_nonneg_left hl (by linarith)
    have h3 : 1 - ε ≤ (1 + a) / (1 + 2 * ε') - b := by nlinarith
    calc (1 - ε) * K ≤ ((1 + a) / (1 + 2 * ε') - b) * K :=
          mul_le_mul_of_nonneg_right h3 hK.le
      _ = K * ((1 + a) / (1 + 2 * ε') - b) := by ring
      _ ≤ H := hlow
  · have h1 : (1 + c) / (1 - 2 * ε') ≤ (1 + η) * (1 / (1 - 2 * ε')) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hm.le
    have h2 : (1 + η) * (1 / (1 - 2 * ε')) ≤ (1 + η) * (1 + ε / 2) :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    have h3 : (1 + c) / (1 - 2 * ε') + e ≤ 1 + ε := by nlinarith
    calc H ≤ K * ((1 + c) / (1 - 2 * ε') + e) := hup
      _ ≤ K * (1 + ε) := mul_le_mul_of_nonneg_left h3 hK.le
      _ = (1 + ε) * K := by ring

/-! ## Proof of Lemma `lem:distance-upper` -/

/-- Proof of Lemma `lem:distance-upper`, the coupling:
`p^NR = 1 - e^(-x) ≤ min(x, 1) = p` for `x = w_u w_v/S ≥ 0`
(a restatement of `one_sub_exp_neg_le_min`). -/
theorem coupling_nr_le_cl {x : ℝ} (hx : 0 ≤ x) : 1 - exp (-x) ≤ min x 1 := by
  rw [min_comm]; exact one_sub_exp_neg_le_min hx

/-- Proof of Lemma `lem:distance-upper`, the coupling: every edge of
`NR_n(w)` is an edge of `CL_n(w)`, hence `d_CL(u,v) ≤ d_NR(u,v)` (as
extended distances, `⊤` when unreachable). -/
theorem coupling_edist_le {V : Type*} {G G' : SimpleGraph V} (h : G ≤ G') (u v : V) :
    G'.edist u v ≤ G.edist u v :=
  SimpleGraph.edist_anti h

/-- Pointwise form of the threshold condition: for `1 ≤ i`, `x ≥ 1`
(in fact `x ≥ 0`) and `γ > 1`,
`(n/i)^(1/(γ-1)) > x ↔ i < n x^(1-γ)`. -/
theorem weight_gt_iff {n x γ : ℝ} {i : ℝ} (hn : 0 ≤ n) (hi : 0 < i) (hx : 0 < x)
    (h1 : 1 < γ) :
    x < (n / i) ^ (1 / (γ - 1)) ↔ i < n * x ^ (1 - γ) := by
  have hg : 0 < γ - 1 := by linarith
  rw [one_div, Real.lt_rpow_inv_iff_of_pos hx.le (div_nonneg hn hi.le) hg,
    lt_div_iff₀ hi, show 1 - γ = -(γ - 1) by ring, Real.rpow_neg hx.le]
  have hxp : 0 < x ^ (γ - 1) := Real.rpow_pos_of_pos hx _
  rw [← div_eq_mul_inv, lt_div_iff₀ hxp, mul_comm]

/-- Proof of Lemma `lem:distance-upper`, hypotheses: for `x ≥ 1`,
`γ > 1` (any `n`),
`#{i ∈ {1..n} : (n/i)^(1/(γ-1)) > x} = ⌈n x^(1-γ)⌉ - 1`
(natural ceiling and truncated subtraction; this is also correct when
`n x^(1-γ) < 1`, where both sides are `0`). -/
theorem tail_count_eq {n : ℕ} {x γ : ℝ} (hx : 1 ≤ x) (h1 : 1 < γ) :
    ((Finset.Icc 1 n).filter
        (fun i : ℕ => x < ((n : ℝ) / i) ^ (1 / (γ - 1)))).card
      = ⌈(n : ℝ) * x ^ (1 - γ)⌉₊ - 1 := by
  have hx0 : 0 < x := by linarith
  have hxle : x ^ (1 - γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hset : (Finset.Icc 1 n).filter
        (fun i : ℕ => x < ((n : ℝ) / i) ^ (1 / (γ - 1)))
      = Finset.Ico 1 ⌈(n : ℝ) * x ^ (1 - γ)⌉₊ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi1, _⟩, hlt⟩
      refine ⟨hi1, ?_⟩
      rw [Nat.lt_ceil]
      exact (weight_gt_iff (Nat.cast_nonneg _) (by exact_mod_cast hi1) hx0 h1).1 hlt
    · rintro ⟨hi1, hlt⟩
      rw [Nat.lt_ceil] at hlt
      refine ⟨⟨hi1, ?_⟩, ?_⟩
      · have : (i : ℝ) < n := by
          calc (i : ℝ) < n * x ^ (1 - γ) := hlt
            _ ≤ n * 1 := mul_le_mul_of_nonneg_left hxle (Nat.cast_nonneg _)
            _ = n := mul_one _
        exact_mod_cast this.le
      · exact (weight_gt_iff (Nat.cast_nonneg _) (by exact_mod_cast hi1) hx0 h1).2 hlt
  rw [hset, Nat.card_Ico]

/-- Proof of Lemma `lem:distance-upper`, hypotheses: with
`y = n x^(1-γ) ≥ 0` and `n > 0`,
`x^(1-γ) - 1/n ≤ (⌈y⌉ - 1)/n ≤ x^(1-γ)` (in fact `<`), i.e.
`x^(1-γ) - 1/n ≤ [1-F_n](x) ≤ x^(1-γ)`.  The subtraction is taken in
`ℕ` as in `tail_count_eq`. -/
theorem tail_fraction_bounds {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q) :
    q - 1 / (n : ℝ) ≤ ((⌈(n : ℝ) * q⌉₊ - 1 : ℕ) : ℝ) / n ∧
      ((⌈(n : ℝ) * q⌉₊ - 1 : ℕ) : ℝ) / n ≤ q := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 ≤ (n : ℝ) * q := mul_nonneg hnr.le hq
  have hc1 : ((n : ℝ) * q) ≤ ⌈(n : ℝ) * q⌉₊ := Nat.le_ceil _
  have hc2 : (⌈(n : ℝ) * q⌉₊ : ℝ) < (n : ℝ) * q + 1 := Nat.ceil_lt_add_one hy
  -- real value of the truncated subtraction
  have hcast : (n : ℝ) * q - 1 ≤ ((⌈(n : ℝ) * q⌉₊ - 1 : ℕ) : ℝ) ∧
      ((⌈(n : ℝ) * q⌉₊ - 1 : ℕ) : ℝ) ≤ (n : ℝ) * q := by
    rcases Nat.eq_zero_or_pos ⌈(n : ℝ) * q⌉₊ with h0 | hpos
    · have hc0 := hc1; rw [h0, Nat.cast_zero] at hc0
      rw [h0]; simp only [zero_tsub, Nat.cast_zero]; constructor <;> linarith
    · rw [Nat.cast_sub hpos, Nat.cast_one]; constructor <;> linarith
  constructor
  · rw [le_div_iff₀ hnr, sub_mul, one_div, inv_mul_cancel₀ hnr.ne']
    linarith [hcast.1]
  · rw [div_le_iff₀ hnr]; linarith [hcast.2]

/-- Proof of Lemma `lem:distance-upper`, hypotheses: `β'` can be chosen,
since `1/2 < 1/(γ-1)` for `1 < γ < 3`. -/
theorem half_lt_inv_gamma_sub_one {γ : ℝ} (h1 : 1 < γ) (h3 : γ < 3) :
    1 / 2 < 1 / (γ - 1) := by
  apply one_div_lt_one_div_of_lt (by linarith); linarith

/-- Proof of Lemma `lem:distance-upper`, hypotheses: for
`β' < 1/(γ-1)`, `γ > 1`, `n ≥ 1` and `1 ≤ x ≤ n^β'`:
`x^(1-γ) ≥ n^(-β'(γ-1))` and `β'(γ-1) < 1`. -/
theorem tail_lower_on_range {γ β' n x : ℝ} (h1 : 1 < γ) (hβ : β' < 1 / (γ - 1))
    (hn : 1 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n ^ β') :
    n ^ (-(β' * (γ - 1))) ≤ x ^ (1 - γ) ∧ β' * (γ - 1) < 1 := by
  have hg : 0 < γ - 1 := by linarith
  refine ⟨?_, by rwa [lt_div_iff₀ hg] at hβ⟩
  calc n ^ (-(β' * (γ - 1))) = (n ^ β') ^ (1 - γ) := by
        rw [← Real.rpow_mul (by linarith)]; congr 1; ring
    _ ≤ x ^ (1 - γ) := Real.rpow_le_rpow_of_nonpos (by linarith) hxn (by linarith)

/-- Proof of Lemma `lem:distance-upper`, hypotheses ("`1/n = o(x^(1-γ)}`
uniformly, so (6.4.1) holds with `c_1 = 1/2` for `n` large"): if
`q ≥ n^(-θ)` with `n > 0` and `n^(1-θ) ≥ 2`, then `q - 1/n ≥ q/2`. -/
theorem tail_half_of_large {n q θ : ℝ} (hn : 0 < n) (hq : n ^ (-θ) ≤ q)
    (hlarge : 2 ≤ n ^ (1 - θ)) : q / 2 ≤ q - 1 / n := by
  have hsplit : n ^ (1 - θ) = n * n ^ (-θ) := by
    rw [show 1 - θ = 1 + -θ by ring, Real.rpow_add hn, Real.rpow_one]
  have hinv : 1 / n ≤ n ^ (-θ) / 2 := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    nlinarith
  linarith

/-- Proof of Lemma `lem:distance-upper`, "Giant-weight vertices lie in
the certified clique": if `√S ≤ n^β'` then `w ≥ n^β'` implies
`w ≥ √S`. -/
theorem giant_subset_certified {S n β' w : ℝ} (hS : √S ≤ n ^ β') (hw : n ^ β' ≤ w) :
    √S ≤ w := hS.trans hw

/-- Proof of Lemma `lem:distance-upper`, "for all `n` large",
`√S ≤ n^β'`: if `S ≤ K n` with `n > 0` and `K ≤ n^(2β'-1)`
(true for `n` large when `β' > 1/2`), then `√S ≤ n^β'`. -/
theorem sqrt_S_le_npow {S K n β' : ℝ} (hn : 0 < n) (hSK : S ≤ K * n)
    (hK : K ≤ n ^ (2 * β' - 1)) : √S ≤ n ^ β' := by
  have h2 : K * n ≤ n ^ (2 * β') := by
    calc K * n ≤ n ^ (2 * β' - 1) * n := mul_le_mul_of_nonneg_right hK hn.le
      _ = n ^ (2 * β') := by
          rw [← Real.rpow_add_one hn.ne']; congr 1; ring
  have h3 : n ^ (2 * β') = (n ^ β') ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
  rw [Real.sqrt_le_left (Real.rpow_nonneg hn.le _)]
  linarith

/-- Proof of Lemma `lem:distance-upper`, "Few vertices of `NR_n(w)` are
far from `Giant_n`": if `∂B_r(v)` (vertices at distance exactly `r`
from `v`) is nonempty, then
`d(v, Giant) ≤ r + d(∂B_r(v), Giant)`, with set distances as infima of
extended graph distances (`⊤` if unreachable).  Holds in any simple
graph, connected or not. -/
theorem dist_set_le_sphere {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ)
    (A : Set V) (hB : ∃ u, G.edist v u = r) :
    ⨅ g ∈ A, G.edist v g ≤
      (r : ℕ∞) + ⨅ u ∈ {u | G.edist v u = r}, ⨅ g ∈ A, G.edist u g := by
  obtain ⟨u0, hu0⟩ := hB
  rw [ENat.add_iInf₂]
  refine le_iInf₂ fun u hu => ?_
  simp only [Set.mem_ofPred_eq] at hu
  rw [ENat.add_iInf₂]
  refine le_iInf₂ fun g hg => ?_
  calc ⨅ g ∈ A, G.edist v g ≤ G.edist v g := iInf₂_le g hg
    _ ≤ G.edist v u + G.edist u g := SimpleGraph.edist_triangle
    _ = (r : ℕ∞) + G.edist u g := by rw [hu]

end ChungLuShells
