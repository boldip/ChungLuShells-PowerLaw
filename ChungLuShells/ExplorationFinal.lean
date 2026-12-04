/-
Copyright (c) 2026. Released under the Apache 2.0 license (see LICENSE).

# The main shell structure on the concrete Chung-Lu model: hypothesis-free theorems

This file combines the one-step bound `eqn:good-event-bound` proved on the Chung-Lu probability
space (`Exploration.one_step`) with the asymptotic steps of `AsymShells.lean`, and delivers
Theorem `thm:main-shells-martingale` (Parts 2 and 3), Corollary `cor:main-shells-growth`,
Theorem `thm:main-shells-uniform` and Corollary `cor:ball-small` with no probabilistic
hypothesis: the only assumptions are `2 < γ < 3` (and `0 < ξ < 1`,
`β < 1 - δ²/2 - 1/(γ-1)` where they appear in the paper).

Notation: the seed is the certified clique `C̄_n = AsymWeights.Cbar γ n`; the shells are
`V(k) = shell ω (Cbar γ n) k` and `W_k = Wt γ n (shell ω (Cbar γ n) k)`; the deterministic
sequence is `w̄_k = wB γ n k`, which is by definition
`AsymShells.wb (AsymModel.lamW γ) (Ssum γ) (Γ(3-γ)) γ n k`; the probability is `μ γ n`.

Main statements:
* `one_step_fixed`, `one_step_uniform`: `eqn:good-event-bound`, for fixed `k < K` and `n`
  large, and uniformly in `k < K(n)`;
* `main_shells_tail_W`, `main_shells_tail_V`: `thm:main-shells-martingale`, Part 2;
* `main_shells_expect_W`, `main_shells_expect_V`, `main_shells_expect_V_W`,
  `main_shells_expect_V_cf`: `thm:main-shells-martingale`, Part 3;
* `main_shells_growth`: `cor:main-shells-growth`;
* `main_shells_uniform`, `main_shells_uniform_smaller`, `main_shells_uniform_expect_W`,
  `main_shells_uniform_expect_V`: `thm:main-shells-uniform`;
* `ball_small`: `cor:ball-small`.
-/
import Mathlib
import ChungLuShells.Exploration
import ChungLuShells.AsymShells
import ChungLuShells.AsymModel
import ChungLuShells.AsymWeights

open MeasureTheory ProbabilityTheory Finset Filter Asymptotics Topology

namespace ChungLuShells

namespace Exploration

open CLModel HaloAssembly AsymModel AsymWeights

set_option linter.unusedSectionVars false

variable {γ : ℝ}

/-! ## The concrete setting -/

/-- The deterministic sequence `w̄_k` of `thm:main-shells-martingale` on the concrete model:
`w̄_0 = W(C̄_n)` (for `n ≥ 1`, see `ev_basic`) and `w̄_{k+1} = Γ(3-γ) S^(3-γ) w̄_k^(γ-2)`. -/
noncomputable abbrev wB (γ : ℝ) (n k : ℕ) : ℝ :=
  AsymShells.wb (lamW γ) (Ssum γ) (Real.Gamma (3 - γ)) γ n k

theorem wB_eq_wseq (γ : ℝ) (n k : ℕ) : wB γ n k = wseq γ n (lamW γ n) k := rfl

theorem Wt_nonneg' (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) : 0 ≤ Wt γ n X :=
  sum_nonneg fun v _ => wt_nonneg γ n v

/-- `W(X) ≤ S`, deterministically. -/
theorem Wt_le_Ssum (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) : Wt γ n X ≤ Ssum γ n :=
  sum_le_sum_of_subset_of_nonneg (subset_univ X) fun v _ _ => wt_nonneg γ n v

/-- `|X| ≤ n`, deterministically. -/
theorem card_le_n {n : ℕ} (X : Finset (Fin n)) : (X.card : ℝ) ≤ n := by
  exact_mod_cast (Finset.card_le_univ X).trans_eq (Fintype.card_fin n)

/-- "Every vertex of `C̄_n` has weight at least `√S`" (proof of `thm:main-shells-uniform`,
point (U3)). -/
theorem sqrt_S_le_wt_of_mem_Cbar (h2 : 2 < γ) {n : ℕ} (hn : 1 ≤ n) {v : Fin n}
    (hv : v ∈ Cbar γ n) : Real.sqrt (Ssum γ n) ≤ wt γ n v := by
  have hS : 0 < Ssum γ n :=
    lt_of_lt_of_le (by exact_mod_cast hn) (n_le_S (by linarith : (1 : ℝ) < γ))
  have hv' : (v : ℕ) < imax γ n := by simpa [Cbar] using hv
  have hx : ((v : ℕ) : ℝ) + 1 ≤ xn γ n := by
    have : ((v : ℕ) : ℝ) + 1 ≤ (imax γ n : ℝ) := by exact_mod_cast hv'
    exact this.trans (imax_le_xn h2 n).1
  have hSa : 0 < Ssum γ n ^ ((γ - 1) / 2) := Real.rpow_pos_of_pos hS _
  have hmul : Ssum γ n ^ ((γ - 1) / 2) * (((v : ℕ) : ℝ) + 1) ≤ n := by
    calc Ssum γ n ^ ((γ - 1) / 2) * (((v : ℕ) : ℝ) + 1)
        ≤ Ssum γ n ^ ((γ - 1) / 2) * xn γ n := mul_le_mul_of_nonneg_left hx hSa.le
      _ = n := by
        unfold xn
        rw [mul_left_comm, ← Real.rpow_add hS]
        simp
  have hdiv : Ssum γ n ^ ((γ - 1) / 2) ≤ (n : ℝ) / (((v : ℕ) : ℝ) + 1) :=
    (le_div_iff₀ (by positivity)).2 hmul
  have hg : (0 : ℝ) < γ - 1 := by linarith
  have key := Real.rpow_le_rpow hSa.le hdiv (by positivity : (0 : ℝ) ≤ 1 / (γ - 1))
  rw [← Real.rpow_mul hS.le] at key
  have he : (γ - 1) / 2 * (1 / (γ - 1)) = 1 / 2 := by field_simp
  rw [he, ← Real.sqrt_eq_rpow] at key
  unfold wt
  exact key

/-- `|C̄_n| ≤ W(C̄_n)/√S`. -/
theorem card_Cbar_le (h2 : 2 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ((Cbar γ n).card : ℝ) ≤ Wt γ n (Cbar γ n) / Real.sqrt (Ssum γ n) :=
  imax_le_weight_div (Cbar γ n) (wt γ n)
    (lt_of_lt_of_le (by exact_mod_cast hn) (n_le_S (by linarith : (1 : ℝ) < γ)))
    fun _ hv => sqrt_S_le_wt_of_mem_Cbar h2 hn hv

/-- The facts on the concrete model that hold for `n` large and are used throughout:
`n ≥ 1`, `λ_n > 0`, `w̄_0 = W(C̄_n)`, `w̄_k > 0` for all `k`, and `|C̄_n| ≤ w̄_0/√S`. -/
theorem ev_basic (h2 : 2 < γ) (h3 : γ < 3) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < lamW γ n ∧ wB γ n 0 = Wt γ n (Cbar γ n) ∧
      (∀ k, 0 < wB γ n k) ∧
      ((Cbar γ n).card : ℝ) ≤ wB γ n 0 / Real.sqrt (Ssum γ n) := by
  filter_upwards [(standing h2 h3).ev] with n hn
  obtain ⟨hn1, hS1, -, -, hl, -⟩ := hn
  have hn' : 1 ≤ n := by exact_mod_cast hn1
  have hl0 : 0 < lamW γ n := by linarith
  have hw0 : wB γ n 0 = Wt γ n (Cbar γ n) := by
    rw [Wt_Cbar h2 n]
    exact wbar_zero_eq h2 hn'
  refine ⟨hn', hl0, hw0,
    fun k => wbar_pos hl0 (Real.Gamma_pos_of_pos (by linarith)) (by linarith) k, ?_⟩
  rw [hw0]
  exact card_Cbar_le h2 hn'

/-- `lemma:uniform` applied to every frontier of weight within a factor `2` of `w`: if such
weights satisfy the conditions `eqn:theta-conditions` for `θ`, and the rate
`C θ^a + C n^(-b)` is at most `ε̂`, then `eqn:good-event-bound2` holds with accuracy `ε̂`. -/
theorem unif_of_theta (h2 : 2 < γ) (h3 : γ < 3) {n : ℕ} (hn : 1 ≤ n) {θ εh w : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hw : 0 < w)
    (hrate : |Cunif γ| * θ ^ min (3 - γ) ((γ - 2) / 2)
      + |Cunif γ| * (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ≤ εh)
    (hθ : ∀ W : ℝ, w / 2 ≤ W → W ≤ 2 * w →
      W / Ssum γ n ≤ θ ∧ 1 / θ ≤ AsymShells.wmax γ n * W / Ssum γ n ∧
        AsymShells.wmax γ n ≤ θ * W) :
    ∀ X : Finset (Fin n), w / 2 ≤ Wt γ n X → Wt γ n X ≤ 2 * w →
      |phi γ n X - Wt γ n X| ≤ εh * Wt γ n X ∧ |Hw γ n X - Mval γ n X| ≤ εh * Mval γ n X := by
  intro X hlo hhi
  have hWpos : 0 < Wt γ n X := by linarith
  have hX : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp [Wt] at hWpos
  have hwm : HaloAssembly.wmax γ n = AsymShells.wmax γ n := rfl
  obtain ⟨c1, c2, c3⟩ := hθ _ hlo hhi
  rw [← hwm] at c2 c3
  have c3' : wstar γ n X hX ≤ θ * Wt γ n X :=
    (Finset.sup'_le hX _ fun v _ => wt_le_wmax (by linarith) v).trans c3
  obtain ⟨u1, u2⟩ := uniform h2 h3 hn hθ0 hθ1 hX c1 c2 c3'
  have hS : 0 < Ssum γ n :=
    lt_of_lt_of_le (by exact_mod_cast hn) (n_le_S (by linarith : (1 : ℝ) < γ))
  have hM0 : 0 ≤ Mval γ n X := by
    unfold Mval
    exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hS.le)
      (Real.rpow_nonneg (div_nonneg hWpos.le hS.le) _)
  have hr : Cunif γ * θ ^ min (3 - γ) ((γ - 2) / 2)
      + Cunif γ * (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ≤ εh := by
    have a1 := mul_le_mul_of_nonneg_right (le_abs_self (Cunif γ))
      (Real.rpow_nonneg hθ0.le (min (3 - γ) ((γ - 2) / 2)))
    have a2 := mul_le_mul_of_nonneg_right (le_abs_self (Cunif γ))
      (Real.rpow_nonneg (Nat.cast_nonneg n) (-((γ - 2) / (γ - 1))))
    linarith
  exact ⟨u1.trans (mul_le_mul_of_nonneg_right hr hWpos.le),
    u2.trans (mul_le_mul_of_nonneg_right hr hM0)⟩

/-! ## Fixed index: `thm:main-shells-martingale` -/

/-- **`eqn:good-event-bound`** on the concrete model, for a fixed horizon `K`, a fixed accuracy
`0 < ε̂ ≤ 1/(8K)` and a fixed `k < K`: for all `n` large enough,
`P[Ω_{k+1}ᶜ] ≤ P[Ω_kᶜ] + 4 exp (-ε̂² w̄_{k+1} / (6 w_max))`. -/
theorem one_step_fixed (h2 : 2 < γ) (h3 : γ < 3) {K : ℕ} {εh : ℝ} (hε0 : 0 < εh)
    (hεK : εh ≤ 1 / (8 * (K : ℝ))) {k : ℕ} (hk : k < K) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real (Good γ (Cbar γ n) (wB γ n) εh (k + 1))ᶜ
        ≤ (μ γ n).real (Good γ (Cbar γ n) (wB γ n) εh k)ᶜ
          + 4 * Real.exp (-(εh ^ 2 * wB γ n (k + 1) / (6 * AsymShells.wmax γ n))) := by
  have St := standing h2 h3
  have hd0 : 0 < γ - 2 := by linarith
  have hd1 : γ - 2 < 1 := by linarith
  have hξ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hξ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / εh)
  filter_upwards [ev_basic h2 h3, AsymShells.U2_theta St hξ0 hξ1,
    AsymShells.U2_rate hd0 hd1 hξ0 hξ1 (abs_nonneg (Cunif γ))
      (a' := min (3 - γ) ((γ - 2) / 2)) (b' := (γ - 2) / (γ - 1))
      (lt_min (by linarith) (by linarith)) (div_pos hd0 (by linarith)),
    AsymShells.K_ge hd0 hd1 hξ1 (max (k + 1) (M + 1)),
    AsymShells.corrections_R St hε0 k, AsymShells.corrections_R' St hε0 k,
    AsymShells.U4_ratio_unif St 1] with n hb hθ hrate hKge hR hR' hcmp
  obtain ⟨hn, hl, hw0, hwpos, hcard⟩ := hb
  have hkK : k < AsymShells.Khor γ (1 / 2) n := by
    have := le_trans (le_max_left _ _) hKge
    omega
  have hMK : (M : ℝ) + 1 ≤ AsymShells.Khor γ (1 / 2) n := by
    exact_mod_cast le_trans (le_max_right _ _) hKge
  have hrate' : |Cunif γ| * Real.exp (-((γ - 2) / 4 * Real.log n ^ (1 / 2 : ℝ)))
        ^ min (3 - γ) ((γ - 2) / 2)
      + |Cunif γ| * (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ≤ εh := by
    refine hrate.trans ?_
    have hKh1 : (1 : ℝ) ≤ AsymShells.Khor γ (1 / 2) n := by
      linarith [Nat.cast_nonneg (α := ℝ) M]
    have hKhε : 1 / εh ≤ (AsymShells.Khor γ (1 / 2) n : ℝ) := by linarith
    have h1 : 1 ≤ (AsymShells.Khor γ (1 / 2) n : ℝ) * εh := by
      rwa [div_le_iff₀ hε0] at hKhε
    have hpos : (0 : ℝ) < AsymShells.Khor γ (1 / 2) n := by linarith
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hpos 2))]
    nlinarith
  exact one_step h2 h3 hn (Cbar γ n) hl hw0 (K := (K : ℝ)) (by exact_mod_cast hk) hε0 hεK
    (unif_of_theta h2 h3 hn (Real.exp_pos _) hθ.1 (hwpos k) hrate' (hθ.2 k hkK))
    (fun _ => hR) (fun _ => hR' _ hcard)
    (by have := hcmp k; rw [one_mul] at this; exact this)

/-- Part 3 of the proof of `thm:main-shells-martingale`, the conclusion of the induction:
for a fixed horizon `K` and accuracy `0 < ε̂ ≤ 1/(8K)`, `P[Ω_Kᶜ] ≤ exp (-n^β)` for `n` large,
for every `β < 1 - δ²/2 - 1/(γ-1)`. -/
theorem good_tail_fixed (h2 : 2 < γ) (h3 : γ < 3) {K : ℕ} {εh : ℝ} (hε0 : 0 < εh)
    (hεK : εh ≤ 1 / (8 * (K : ℝ))) {β : ℝ} (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real (Good γ (Cbar γ n) (wB γ n) εh K)ᶜ ≤ Real.exp (-((n : ℝ) ^ β)) :=
  (AsymShells.part2_tail (standing h2 h3) K hε0
    (fun n k => (μ γ n).real (Good γ (Cbar γ n) (wB γ n) εh k)ᶜ)
    (Eventually.of_forall fun n => by simp [Good_zero])
    (fun _ hk => one_step_fixed h2 h3 hε0 hεK hk) hβ).1

/-- **Theorem `thm:main-shells-martingale`, Part 2, weights**: for every fixed `k`, `ε > 0`
and `β < 1 - δ²/2 - 1/(γ-1)`, for all `n` large enough,
`P[|W_k - w̄_k| > ε w̄_k] ≤ exp (-n^β)`. -/
theorem main_shells_tail_W (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) {ε : ℝ} (hε : 0 < ε) {β : ℝ}
    (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real {ω | ε * wB γ n k < |Wt γ n (shell ω (Cbar γ n) k) - wB γ n k|}
        ≤ Real.exp (-((n : ℝ) ^ β)) := by
  obtain ⟨hh0, hhK, hhε⟩ := eps_hat_choice hε k
  have hεK : min (ε / (4 * ((k : ℝ) + 1))) (1 / (8 * ((k : ℝ) + 1)))
      ≤ 1 / (8 * ((k + 1 : ℕ) : ℝ)) := by push_cast; exact hhK
  filter_upwards [good_tail_fixed h2 h3 (K := k + 1) hh0 hεK hβ, ev_basic h2 h3] with n hn hb
  obtain ⟨-, -, hw0, hwpos, -⟩ := hb
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  intro ω hω hgood
  simp only [Set.mem_ofPred_eq] at hω
  refine absurd hω (not_lt.2 ?_)
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    rw [shell_zero, ← hw0, sub_self, abs_zero]
    exact mul_nonneg hε.le (hwpos 0).le
  · have h1 := (hgood k hk (Nat.le_succ k)).1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hwpos k).le)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- **Theorem `thm:main-shells-martingale`, Part 2, sizes**: for every fixed `k`, `ε > 0`
and `β < 1 - δ²/2 - 1/(γ-1)`, for all `n` large enough,
`P[||V(k+1)| - w̄_k| > ε w̄_k] ≤ exp (-n^β)`. -/
theorem main_shells_tail_V (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) {ε : ℝ} (hε : 0 < ε) {β : ℝ}
    (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real
          {ω | ε * wB γ n k < |((shell ω (Cbar γ n) (k + 1)).card : ℝ) - wB γ n k|}
        ≤ Real.exp (-((n : ℝ) ^ β)) := by
  obtain ⟨hh0, hhK, hhε⟩ := eps_hat_choice hε k
  have hεK : min (ε / (4 * ((k : ℝ) + 1))) (1 / (8 * ((k : ℝ) + 1)))
      ≤ 1 / (8 * ((k + 1 : ℕ) : ℝ)) := by push_cast; exact hhK
  filter_upwards [good_tail_fixed h2 h3 (K := k + 1) hh0 hεK hβ, ev_basic h2 h3] with n hn hb
  obtain ⟨-, -, hw0, hwpos, -⟩ := hb
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  intro ω hω hgood
  simp only [Set.mem_ofPred_eq] at hω
  refine absurd hω (not_lt.2 ?_)
  have h1 := (hgood (k + 1) (by omega) le_rfl).2
  rw [Nat.add_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hwpos k).le)
  push_cast
  exact hhε

theorem beta0_pos (h2 : 2 < γ) (h3 : γ < 3) : 0 < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1) :=
  (beta_exponent_ge h2 h3 0).2

/-- **Theorem `thm:main-shells-martingale`, Part 3, weights**:
`E[W_k] ∼ Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)`. -/
theorem main_shells_expect_W (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (fun n : ℕ => ∫ ω, Wt γ n (shell ω (Cbar γ n) k) ∂(μ γ n)) ~[atTop]
      fun n => AsymShells.cf (Ssum γ) (Real.Gamma (3 - γ)) γ n k := by
  have hβ0 := beta0_pos h2 h3
  exact AsymShells.part3_expect_W (standing h2 h3) k (Ω := fun n => Ω n) (fun n => μ γ n)
    (fun n ω => Wt γ n (shell ω (Cbar γ n) k)) (fun n => measurable_config _)
    (Eventually.of_forall fun n => Eventually.of_forall fun ω =>
      ⟨Wt_nonneg' γ _, Wt_le_Ssum γ _⟩)
    (β := (1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) / 2) (by linarith)
    (fun ε hε => main_shells_tail_W h2 h3 k hε (by linarith))

/-- **Theorem `thm:main-shells-martingale`, Part 3, sizes**: `E|V(k+1)| ∼ w̄_k`. -/
theorem main_shells_expect_V (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (fun n : ℕ => ∫ ω, ((shell ω (Cbar γ n) (k + 1)).card : ℝ) ∂(μ γ n)) ~[atTop]
      fun n => wB γ n k := by
  have hβ0 := beta0_pos h2 h3
  exact AsymShells.part3_expect_V (standing h2 h3) k (Ω := fun n => Ω n) (fun n => μ γ n)
    (fun n ω => ((shell ω (Cbar γ n) (k + 1)).card : ℝ)) (fun n => measurable_config _)
    (Eventually.of_forall fun n => Eventually.of_forall fun ω =>
      ⟨Nat.cast_nonneg _, card_le_n _⟩)
    (β := (1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) / 2) (by linarith)
    (fun ε hε => main_shells_tail_V h2 h3 k hε (by linarith))

/-- **Theorem `thm:main-shells-martingale`, Part 3**: `E|V(k+1)| ∼ E[W_k]`. -/
theorem main_shells_expect_V_W (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (fun n : ℕ => ∫ ω, ((shell ω (Cbar γ n) (k + 1)).card : ℝ) ∂(μ γ n)) ~[atTop]
      fun n : ℕ => ∫ ω, Wt γ n (shell ω (Cbar γ n) k) ∂(μ γ n) :=
  AsymShells.part3_V_equiv_W (standing h2 h3) k _ _ (main_shells_expect_V h2 h3 k)
    (main_shells_expect_W h2 h3 k)

/-- **Theorem `thm:main-shells-martingale`, Part 3**, closed form for the sizes:
`E|V(k+1)| ∼ Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)`. -/
theorem main_shells_expect_V_cf (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (fun n : ℕ => ∫ ω, ((shell ω (Cbar γ n) (k + 1)).card : ℝ) ∂(μ γ n)) ~[atTop]
      fun n => AsymShells.cf (Ssum γ) (Real.Gamma (3 - γ)) γ n k :=
  (main_shells_expect_V h2 h3 k).trans (part1 h2 h3 k)

/-- **Corollary `cor:main-shells-growth`**: for every fixed `k ≥ 0`,
`E|V(k)| = o(E|V(k+1)|)`. -/
theorem main_shells_growth (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (fun n : ℕ => ∫ ω, ((shell ω (Cbar γ n) k).card : ℝ) ∂(μ γ n)) =o[atTop]
      fun n : ℕ => ∫ ω, ((shell ω (Cbar γ n) (k + 1)).card : ℝ) ∂(μ γ n) := by
  refine AsymShells.cor_growth (standing h2 h3)
    (fun n k => ∫ ω, ((shell ω (Cbar γ n) k).card : ℝ) ∂(μ γ n))
    (fun k => main_shells_expect_V h2 h3 k) ?_ k
  filter_upwards [ev_basic h2 h3] with n hb
  obtain ⟨-, -, -, -, hcard⟩ := hb
  have hc : ∫ ω, ((shell ω (Cbar γ n) 0).card : ℝ) ∂(μ γ n) = (Cbar γ n).card := by simp
  rw [hc]
  exact ⟨Nat.cast_nonneg _, hcard⟩

/-! ## Growing horizon: `thm:main-shells-uniform` and `cor:ball-small` -/

variable {ξ : ℝ}

/-- The accuracy `ε̂_n = 1/(8 K(n)²)` of the proof of `thm:main-shells-uniform`. -/
noncomputable abbrev epsU (γ ξ : ℝ) (n : ℕ) : ℝ := 1 / (8 * (AsymShells.Khor γ ξ n : ℝ) ^ 2)

/-- **`eqn:good-event-bound`** on the concrete model, uniformly in `k < K(n)` (point (U5) of
the proof of `thm:main-shells-uniform`: "by (U1)-(U4), the one-step bound holds for all
`0 ≤ k < K(n)` once `n` is large enough"), with `K(n) = Khor γ ξ n` and `ε̂_n = 1/(8K(n)²)`. -/
theorem one_step_uniform (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k < AsymShells.Khor γ ξ n,
      (μ γ n).real (Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) (k + 1))ᶜ
        ≤ (μ γ n).real (Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) k)ᶜ
          + 4 * Real.exp (-((1 / (8 * (AsymShells.Khor γ ξ n : ℝ) ^ 2)) ^ 2 * wB γ n (k + 1)
              / (6 * AsymShells.wmax γ n))) := by
  have St := standing h2 h3
  have hd0 : 0 < γ - 2 := by linarith
  have hd1 : γ - 2 < 1 := by linarith
  filter_upwards [ev_basic h2 h3, AsymShells.U2_theta St hξ0 hξ1,
    AsymShells.U2_rate hd0 hd1 hξ0 hξ1 (abs_nonneg (Cunif γ))
      (a' := min (3 - γ) ((γ - 2) / 2)) (b' := (γ - 2) / (γ - 1))
      (lt_min (by linarith) (by linarith)) (div_pos hd0 (by linarith)),
    AsymShells.U3_corrections St hξ0 hξ1,
    AsymShells.U4_ratio_unif St 1] with n hb hθ hrate hU3 hcmp
  intro k hk
  obtain ⟨hn, hl, hw0, hwpos, hcard⟩ := hb
  have hK1 : (1 : ℝ) ≤ AsymShells.Khor γ ξ n := by
    exact_mod_cast (by omega : 1 ≤ AsymShells.Khor γ ξ n)
  have hKpos : (0 : ℝ) < AsymShells.Khor γ ξ n := by linarith
  have hε0 : 0 < epsU γ ξ n := div_pos one_pos (mul_pos (by norm_num) (pow_pos hKpos 2))
  have hεK : epsU γ ξ n ≤ 1 / (8 * (AsymShells.Khor γ ξ n : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact one_step h2 h3 hn (Cbar γ n) hl hw0 (K := (AsymShells.Khor γ ξ n : ℝ))
    (by exact_mod_cast hk) hε0 hεK
    (unif_of_theta h2 h3 hn (Real.exp_pos _) hθ.1 (hwpos k) hrate (hθ.2 k hk))
    (fun hk1 => by
      have := (hU3 k hk1 hk).1 (fun j => 2 * wB γ n j) (fun j _ => le_rfl)
      rw [← mul_sum] at this
      exact this)
    (fun hk1 => (hU3 k hk1 hk).2 _ hcard)
    (by have := hcmp k; rw [one_mul] at this; exact this)

/-- Point (U5) of the proof of `thm:main-shells-uniform`: `P[Ω_{K(n)}ᶜ] ≤ exp (-n^β)` for `n`
large, for every `β < 1 - δ²/2 - 1/(γ-1)`. -/
theorem good_tail_uniform (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {β : ℝ}
    (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real (Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) (AsymShells.Khor γ ξ n))ᶜ
        ≤ Real.exp (-((n : ℝ) ^ β)) :=
  AsymShells.U5_tail (standing h2 h3) hξ0 hξ1
    (fun n k => (μ γ n).real (Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) k)ᶜ)
    (Eventually.of_forall fun n => by simp [Good_zero])
    (one_step_uniform h2 h3 hξ0 hξ1) hβ

/-- On `Ω_{K(n)}`, with `ε̂_n = 1/(8K(n)²)`: for all `1 ≤ k ≤ K(n)`,
`|W_k - w̄_k| ≤ ε_n w̄_k` and `||V(k)| - w̄_{k-1}| ≤ ε_n w̄_{k-1}`, with `ε_n = 1/(2K(n))`. -/
theorem good_uniform_dev {n : ℕ} {ω : Ω n} (hwpos : ∀ k, 0 < wB γ n k)
    (hω : ω ∈ Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) (AsymShells.Khor γ ξ n)) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ AsymShells.Khor γ ξ n) :
    |Wt γ n (shell ω (Cbar γ n) k) - wB γ n k|
        ≤ 1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) * wB γ n k ∧
      |((shell ω (Cbar γ n) k).card : ℝ) - wB γ n (k - 1)|
        ≤ 1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) * wB γ n (k - 1) := by
  obtain ⟨a, b⟩ := hω k hk1 hk
  have hkK : (k : ℝ) ≤ AsymShells.Khor γ ξ n := by exact_mod_cast hk
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hKpos : (0 : ℝ) < AsymShells.Khor γ ξ n := by linarith
  have hcoef : 4 * (k : ℝ) * epsU γ ξ n ≤ 1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hKpos 2))
      (mul_pos two_pos hKpos)]
    nlinarith [mul_le_mul_of_nonneg_right hkK hKpos.le]
  exact ⟨a.trans (mul_le_mul_of_nonneg_right hcoef (hwpos k).le),
    b.trans (mul_le_mul_of_nonneg_right hcoef (hwpos (k - 1)).le)⟩

/-- **Theorem `thm:main-shells-uniform`**, the displayed probability bound: with
`K(n) = ⌊(1-ξ) log log n / log (1/δ)⌋` and `ε_n = 1/(2K(n))`, for every
`β < 1 - δ²/2 - 1/(γ-1)` and all `n` large enough,
`P[∃ k ∈ {1, …, K(n)} : |W_k - w̄_k| > ε_n w̄_k or ||V(k)| - w̄_{k-1}| > ε_n w̄_{k-1}]
  ≤ exp (-n^β)`. -/
theorem main_shells_uniform (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {β : ℝ}
    (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real {ω | ∃ k, 1 ≤ k ∧ k ≤ AsymShells.Khor γ ξ n ∧
        (1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) * wB γ n k
            < |Wt γ n (shell ω (Cbar γ n) k) - wB γ n k| ∨
          1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) * wB γ n (k - 1)
            < |((shell ω (Cbar γ n) k).card : ℝ) - wB γ n (k - 1)|)}
        ≤ Real.exp (-((n : ℝ) ^ β)) := by
  filter_upwards [good_tail_uniform h2 h3 hξ0 hξ1 hβ, ev_basic h2 h3] with n hn hb
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  rintro ω ⟨k, hk1, hk, hor⟩ hgood
  obtain ⟨a, b⟩ := good_uniform_dev hb.2.2.2.1 hgood hk1 hk
  rcases hor with h | h
  · exact absurd h (not_lt.2 a)
  · exact absurd h (not_lt.2 b)

/-- **Theorem `thm:main-shells-uniform`**, last sentence: "the same conclusions hold for any
smaller horizon `K'(n) ≤ K(n)`" (with `ε_n = 1/(2K'(n))`). -/
theorem main_shells_uniform_smaller (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    {β : ℝ} (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) (K' : ℕ → ℕ)
    (hK' : ∀ n, K' n ≤ AsymShells.Khor γ ξ n) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real {ω | ∃ k, 1 ≤ k ∧ k ≤ K' n ∧
        (1 / (2 * (K' n : ℝ)) * wB γ n k < |Wt γ n (shell ω (Cbar γ n) k) - wB γ n k| ∨
          1 / (2 * (K' n : ℝ)) * wB γ n (k - 1)
            < |((shell ω (Cbar γ n) k).card : ℝ) - wB γ n (k - 1)|)}
        ≤ Real.exp (-((n : ℝ) ^ β)) := by
  filter_upwards [main_shells_uniform h2 h3 hξ0 hξ1 hβ, ev_basic h2 h3] with n hn hb
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  rintro ω ⟨k, hk1, hk, hor⟩
  have hwpos := hb.2.2.2.1
  have hK'1 : (1 : ℝ) ≤ K' n := by exact_mod_cast hk1.trans hk
  have hK'K : (K' n : ℝ) ≤ AsymShells.Khor γ ξ n := by exact_mod_cast hK' n
  have hc : 1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) ≤ 1 / (2 * (K' n : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  refine ⟨k, hk1, hk.trans (hK' n), ?_⟩
  rcases hor with h | h
  · exact Or.inl ((mul_le_mul_of_nonneg_right hc (hwpos k).le).trans_lt h)
  · exact Or.inr ((mul_le_mul_of_nonneg_right hc (hwpos (k - 1)).le).trans_lt h)

/-- **Theorem `thm:main-shells-uniform`**, expectations of the weights: uniformly in
`1 ≤ k ≤ K(n)`, `E[W_k] = w̄_k (1 + O(1/log log n))`. -/
theorem main_shells_uniform_expect_W (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ AsymShells.Khor γ ξ n →
      |∫ ω, Wt γ n (shell ω (Cbar γ n) k) ∂(μ γ n) - wB γ n k|
        ≤ C / Real.log (Real.log n) * wB γ n k := by
  have hβ0 := beta0_pos h2 h3
  refine AsymShells.expect_unif_W (standing h2 h3) hξ0 hξ1 (Ω := fun n => Ω n)
    (fun n => μ γ n) (fun n k ω => Wt γ n (shell ω (Cbar γ n) k))
    (fun n k => measurable_config _)
    (Eventually.of_forall fun n k => Eventually.of_forall fun ω =>
      ⟨Wt_nonneg' γ _, Wt_le_Ssum γ _⟩)
    (β := (1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) / 2) (by linarith) ?_
  filter_upwards [main_shells_uniform h2 h3 hξ0 hξ1
    (β := (1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) / 2) (by linarith)] with n hn k hk1 hk
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  intro ω hω
  exact ⟨k, hk1, hk, Or.inl hω⟩

/-- **Theorem `thm:main-shells-uniform`**, expectations of the sizes: uniformly in
`1 ≤ k ≤ K(n)`, `E|V(k)| = w̄_{k-1} (1 + O(1/log log n))`. -/
theorem main_shells_uniform_expect_V (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ AsymShells.Khor γ ξ n →
      |∫ ω, ((shell ω (Cbar γ n) k).card : ℝ) ∂(μ γ n) - wB γ n (k - 1)|
        ≤ C / Real.log (Real.log n) * wB γ n (k - 1) := by
  have hβ0 := beta0_pos h2 h3
  refine AsymShells.expect_unif_V (standing h2 h3) hξ0 hξ1 (Ω := fun n => Ω n)
    (fun n => μ γ n) (fun n k ω => ((shell ω (Cbar γ n) k).card : ℝ))
    (fun n k => measurable_config _)
    (Eventually.of_forall fun n k => Eventually.of_forall fun ω =>
      ⟨Nat.cast_nonneg _, card_le_n _⟩)
    (β := (1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) / 2) (by linarith) ?_
  filter_upwards [main_shells_uniform h2 h3 hξ0 hξ1
    (β := (1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) / 2) (by linarith)] with n hn k hk1 hk
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hn
  intro ω hω
  exact ⟨k, hk1, hk, Or.inr hω⟩

/-- **Corollary `cor:ball-small`**: for every `β < 1 - δ²/2 - 1/(γ-1)` and `n` large, with
probability at least `1 - exp (-n^β)`,
`|B(K(n))| = |C̄_n| + ∑_{k=1}^{K(n)} |V(k)| ≤ n exp (-(δ/8) (log n)^ξ)`
(which is `o(n)`: `AsymShells.ball_small_littleO`). -/
theorem ball_small (h2 : 2 < γ) (h3 : γ < 3) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {β : ℝ}
    (hβ : β < 1 - (γ - 2) ^ 2 / 2 - 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop,
      (μ γ n).real {ω | (n : ℝ) * Real.exp (-((γ - 2) / 8 * Real.log n ^ ξ))
          < ((ball ω (Cbar γ n) (AsymShells.Khor γ ξ n)).card : ℝ)}
        ≤ Real.exp (-((n : ℝ) ^ β)) := by
  have h := AsymShells.ball_small_prob (standing h2 h3) hξ0 hξ1 (Ω := fun n => Ω n)
    (fun n => μ γ n) (fun n => ((Cbar γ n).card : ℝ))
    (fun n ω j => ((shell ω (Cbar γ n) j).card : ℝ))
    (fun n => (Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) (AsymShells.Khor γ ξ n))ᶜ) (β := β)
    (by
      filter_upwards [ev_basic h2 h3] with n hb
      exact hb.2.2.2.2)
    (by
      filter_upwards [ev_basic h2 h3] with n hb ω hω k hk
      have hg : ω ∈ Good γ (Cbar γ n) (wB γ n) (epsU γ ξ n) (AsymShells.Khor γ ξ n) := by
        by_contra hcon
        exact hω hcon
      obtain ⟨-, b⟩ := good_uniform_dev hb.2.2.2.1 hg (k := k + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at b
      have hw := hb.2.2.2.1 k
      have hK1 : (1 : ℝ) ≤ AsymShells.Khor γ ξ n := by
        exact_mod_cast (by omega : 1 ≤ AsymShells.Khor γ ξ n)
      have hc : 1 / (2 * (AsymShells.Khor γ ξ n : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hb2 := (abs_le.1 b).2
      nlinarith [mul_le_mul_of_nonneg_right hc hw.le])
    (good_tail_uniform h2 h3 hξ0 hξ1 hβ)
  filter_upwards [h] with n hn
  simpa only [card_ball] using hn

end Exploration

end ChungLuShells
