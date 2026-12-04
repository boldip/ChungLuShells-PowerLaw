/-
Copyright (c) 2026. Released under Apache 2.0 license.

# Wiring the asymptotic modules on the concrete model

`AsymHalo` states its certified-clique results for an arbitrary family of
vertex sets `C̄_n` that is eventually nonempty and satisfies Lemma `lemma:W`
(`W(C̄_n) ∼ S^((4-γ)/2)`); `AsymWeights` proves these facts for the concrete
certified clique `C̄_n = {1, …, i_max}`, `i_max = ⌊n S^(-(γ-1)/2)⌋`. This file
plugs one into the other, so that the halo theorems hold for the concrete
`C̄_n` with no assumption on it, and the clique-size and clique-weight
sandwiches of Theorems `thm:clique-size` and `thm:clique-weight` discharge the
corresponding hypotheses of Theorem `thm:central-halo-size`.
-/
import ChungLuShells.AsymWeights
import ChungLuShells.AsymHalo
import ChungLuShells.AsymShells
import ChungLuShells.CentralSteps

open Real Filter Asymptotics MeasureTheory ProbabilityTheory Topology

namespace ChungLuShells

namespace AsymModel

open HaloAssembly

variable {γ : ℝ}

/-- The concrete certified clique is eventually nonempty (`i_max → ∞`). -/
theorem Cbar_eventually_nonempty (h2 : 2 < γ) (h3 : γ < 3) :
    ∀ᶠ n : ℕ in atTop, (AsymWeights.Cbar γ n).Nonempty := by
  filter_upwards [AsymWeights.clique_hyps_eventually h2 h3 1] with n hn
  have h1 : 0 < n := by omega
  refine ⟨⟨0, h1⟩, ?_⟩
  simp only [AsymWeights.Cbar, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hn.1

/-- **Lemma `lemma:W`** for the concrete certified clique, in the form used by
`AsymHalo`: `W(C̄_n) ∼ S^((4-γ)/2)`. -/
theorem lemmaW_Cbar (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => Wt γ n (AsymWeights.Cbar γ n)) ~[atTop]
      (fun n => Ssum γ n ^ ((4 - γ) / 2)) := by
  have h : (fun n => Wt γ n (AsymWeights.Cbar γ n)) = fun n => AsymWeights.Wbar γ n :=
    funext fun n => AsymWeights.Wt_Cbar h2 n
  rw [h]
  exact AsymWeights.lemmaW_equiv_S h2 h3

/-- **Theorem `thm:maincliquehalo`** for the concrete certified clique:
`E|∂C̄_n| = φ(C̄_n) ∼ W(C̄_n)`. -/
theorem maincliquehalo (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => phi γ n (AsymWeights.Cbar γ n)) ~[atTop]
      (fun n => Wt γ n (AsymWeights.Cbar γ n)) :=
  AsymHalo.maincliquehalo h2 h3 _ (Cbar_eventually_nonempty h2 h3) (lemmaW_Cbar h2 h3)

/-- **Corollary `cor:certified-halo-weight`** for the concrete certified clique:
`E[W(∂C̄_n)] = H(C̄_n) ∼ Γ(3-γ) S (W(C̄_n)/S)^(γ-2)
 ∼ Γ(3-γ) ((γ-1)/(γ-2))^(1-(γ-2)²/2) n^(1-(γ-2)²/2)`. -/
theorem certified_halo_weight (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => Hw γ n (AsymWeights.Cbar γ n)) ~[atTop]
        (fun n => Mval γ n (AsymWeights.Cbar γ n)) ∧
      (fun n => Mval γ n (AsymWeights.Cbar γ n)) ~[atTop]
        (fun n : ℕ => Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2)
          * (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) :=
  AsymHalo.certified_halo_weight h2 h3 _ (Cbar_eventually_nonempty h2 h3) (lemmaW_Cbar h2 h3)

/-- `i_max = O(n^((3-γ)/2))` (from Theorem `thm:mainclique`), in the form used
by `AsymHalo`. -/
theorem imax_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (AsymWeights.imax γ n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)) :=
  (AsymWeights.imax_isTheta h2 h3).isBigO

/-- `h_n - i_max = O(n^(3-γ))` (Section `sec:halocentralclique`), the size of
the deterministic part `A` of the halo of the central clique. -/
theorem hn_sub_imax_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (AsymWeights.hn γ n : ℝ) - AsymWeights.imax γ n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 - γ)) := by
  have hpow : (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 - γ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact (AsymWeights.hn_isTheta h2 h3).isBigO.sub ((imax_isBigO h2 h3).trans hpow)

/-! ### The two orders used in the proof of `thm:central-halo-weight` -/

/-- `h_n ≥ c n^(3-γ)` eventually, for some `c > 0` (from `h_n = Θ(n^(3-γ))`). -/
theorem hn_lower (h2 : 2 < γ) (h3 : γ < 3) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (3 - γ) ≤ AsymWeights.hn γ n := by
  obtain ⟨C, hC, hb⟩ := (AsymWeights.hn_isTheta h2 h3).symm.isBigO.exists_pos
  refine ⟨1 / C, by positivity, ?_⟩
  filter_upwards [hb.bound, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC]
  linarith

/-- `h_n ≤ n` eventually. -/
theorem hn_le_n (h2 : 2 < γ) (h3 : γ < 3) :
    ∀ᶠ n : ℕ in atTop, AsymWeights.hn γ n ≤ n := by
  have ho := (AsymWeights.hn_isTheta h2 h3).isBigO.trans_isLittleO
    (AsymWeights.natPow_isLittleO (p := 3 - γ) (q := 1) (by linarith))
  filter_upwards [ho.def one_pos] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, one_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  exact_mod_cast hn

/-- The weight `w_{h_n+1} = (n/(h_n+1))^(1/(γ-1))` of the first vertex beyond
`h_n` (proof of Theorem `thm:central-halo-weight`). -/
noncomputable def whn (γ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) / ((AsymWeights.hn γ n : ℝ) + 1)) ^ (1 / (γ - 1))

/-- Proof of Theorem `thm:central-halo-weight`: "since `h_n = Θ(n^(3-γ))`, we
have `w_{h_n+1} = O(n^((γ-2)/(γ-1)))`". -/
theorem whn_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => whn γ n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((γ - 2) / (γ - 1))) := by
  obtain ⟨c, hc, hb⟩ := hn_lower h2 h3
  have hρ : 0 ≤ 1 / (γ - 1) := by
    have : 0 < γ - 1 := by linarith
    positivity
  refine IsBigO.of_bound ((1 / c) ^ (1 / (γ - 1))) ?_
  filter_upwards [hb, eventually_ge_atTop 1] with n hb hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : 0 < (n : ℝ) ^ (3 - γ) := by positivity
  have hw0 : 0 ≤ whn γ n := by unfold whn; positivity
  rw [Real.norm_of_nonneg hw0, Real.norm_of_nonneg (by positivity)]
  have hle : (n : ℝ) / ((AsymWeights.hn γ n : ℝ) + 1) ≤ 1 / c * ((n : ℝ) / (n : ℝ) ^ (3 - γ)) := by
    calc (n : ℝ) / ((AsymWeights.hn γ n : ℝ) + 1) ≤ (n : ℝ) / (c * (n : ℝ) ^ (3 - γ)) :=
          div_le_div_of_nonneg_left hn0.le (by positivity) (by linarith)
      _ = 1 / c * ((n : ℝ) / (n : ℝ) ^ (3 - γ)) := by field_simp
  calc whn γ n ≤ (1 / c * ((n : ℝ) / (n : ℝ) ^ (3 - γ))) ^ (1 / (γ - 1)) :=
        Real.rpow_le_rpow (by positivity) hle hρ
    _ = (1 / c) ^ (1 / (γ - 1)) * (n : ℝ) ^ ((γ - 2) / (γ - 1)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          halo_weight_whn_exponent hn0 (by linarith)]

/-- The quantity `T = (1/S) Σ_{i>h_n} w_i²` of the proof of Theorem
`thm:central-halo-weight` (`E[Y^(w)] ≤ T · E[Σ_{j∈D_n} w_j]`). -/
noncomputable def Tsum (γ : ℝ) (n : ℕ) : ℝ :=
  1 / Ssum γ n * ∑ i ∈ Finset.Ioc (AsymWeights.hn γ n) n, (((n : ℝ) / i) ^ (1 / (γ - 1))) ^ 2

/-- Proof of Theorem `thm:central-halo-weight`: "hence
`(1/S) Σ_{i>h_n} w_i² = O(n^((3-γ)(γ-2)/(γ-1)))`" (integral comparison of the
tail sum, `tail_sum_weights_sq_le`, together with `h_n = Θ(n^(3-γ))` and
`S ≥ n`). -/
theorem Tsum_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => Tsum γ n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 - γ) * (γ - 2) / (γ - 1))) := by
  obtain ⟨c, hc, hb⟩ := hn_lower h2 h3
  have hg1 : 0 < γ - 1 := by linarith
  have hg3 : 0 < 3 - γ := by linarith
  set q := (3 - γ) / (γ - 1) with hq
  have hq0 : 0 < q := by positivity
  set K := (γ - 1) / (3 - γ) with hK
  have hK0 : 0 < K := by positivity
  refine IsBigO.of_bound (K * c ^ (-q)) ?_
  filter_upwards [hb, hn_le_n h2 h3, eventually_ge_atTop 1,
    (AsymWeights.tendsto_natPow (by linarith : (0 : ℝ) < 3 - γ)).eventually_ge_atTop (1 / c)]
    with n hb hle hn1 hbig
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hh1' : 1 ≤ AsymWeights.hn γ n := by
    have : (1 : ℝ) ≤ AsymWeights.hn γ n := by
      have h1c : 1 ≤ c * (n : ℝ) ^ (3 - γ) := by
        rw [div_le_iff₀ hc] at hbig; linarith
      linarith
    exact_mod_cast this
  have hS := S_pos (by linarith : (1 : ℝ) < γ) hn1
  have hnS : (n : ℝ) ≤ Ssum γ n := n_le_S (by linarith)
  have hsum := tail_sum_weights_sq_le (by linarith : (1 : ℝ) < γ) h3 hh1' hle
  have hsum0 : 0 ≤ ∑ i ∈ Finset.Ioc (AsymWeights.hn γ n) n,
      (((n : ℝ) / i) ^ (1 / (γ - 1))) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hT0 : 0 ≤ Tsum γ n := by unfold Tsum; positivity
  rw [Real.norm_of_nonneg hT0, Real.norm_of_nonneg (by positivity)]
  have hhpow : (AsymWeights.hn γ n : ℝ) ^ (-q) ≤ c ^ (-q) * (n : ℝ) ^ (-((3 - γ) * q)) := by
    calc (AsymWeights.hn γ n : ℝ) ^ (-q) ≤ (c * (n : ℝ) ^ (3 - γ)) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hb (by linarith)
      _ = c ^ (-q) * (n : ℝ) ^ (-((3 - γ) * q)) := by
          rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hn0.le]
          ring_nf
  have hexp : (n : ℝ) ^ (2 / (γ - 1)) * (n : ℝ) ^ (-((3 - γ) * q)) / n
      = (n : ℝ) ^ ((3 - γ) * (γ - 2) / (γ - 1)) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_sub_one hn0.ne']
    congr 1
    rw [hq]; field_simp; ring
  calc Tsum γ n ≤ 1 / (n : ℝ) * (K * (n : ℝ) ^ (2 / (γ - 1))
        * (c ^ (-q) * (n : ℝ) ^ (-((3 - γ) * q)))) := by
        unfold Tsum
        apply mul_le_mul (one_div_le_one_div_of_le hn0 hnS) _ hsum0 (by positivity)
        refine hsum.trans ?_
        exact mul_le_mul_of_nonneg_left hhpow (by positivity)
    _ = K * c ^ (-q) * ((n : ℝ) ^ (2 / (γ - 1)) * (n : ℝ) ^ (-((3 - γ) * q)) / n) := by
        field_simp
    _ = K * c ^ (-q) * (n : ℝ) ^ ((3 - γ) * (γ - 2) / (γ - 1)) := by rw [hexp]

section central

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem `thm:central-halo-size`** on the concrete model. The hypotheses
left are exactly the probabilistic inputs of the paper: the decomposition
`|∂C_n| = A + B + R` with `0 ≤ A ≤ h_n - i_max`, the expectation identity
`φ(C̄_n) = (h_n - i_max) + E[B]`, the variance bound `Var B ≤ E[B]`, the bound
`E|R| ≤ (E|C_n| - i_max) + E[Y]` with `E[Y] ≤ E[W(C_n)] - W(C̄_n)`
(eq:greedy-independence), and the two sandwiches of Theorems `thm:clique-size`
and `thm:clique-weight` for `E := E|C_n|`, `F := E[W(C_n)]`. Conclusions:
`E|∂C_n| ∼ W(C̄_n)`, `E|∂C_n| ∼ E[W(C_n)]` and
`|∂C_n|/E|∂C_n| → 1` in probability. -/
theorem central_halo_size (h2 : 2 < γ) (h3 : γ < 3)
    (Hs A B R : ℕ → Ω → ℝ) (hdec : ∀ n ω, Hs n ω = A n ω + B n ω + R n ω)
    (hA : ∀ n ω, 0 ≤ A n ω ∧ A n ω ≤ (AsymWeights.hn γ n : ℝ) - AsymWeights.imax γ n)
    (hAi : ∀ n, Integrable (A n) μ)
    (hB2 : ∀ n, MemLp (B n) 2 μ)
    (hEB : ∀ n, phi γ n (AsymWeights.Cbar γ n)
      = ((AsymWeights.hn γ n : ℝ) - AsymWeights.imax γ n) + μ[B n])
    (hVB : ∀ n, variance (B n) μ ≤ μ[B n])
    (hRi : ∀ n, Integrable (R n) μ)
    (E F EY : ℕ → ℝ)
    (hE : ∀ᶠ n in atTop, (AsymWeights.imax γ n : ℝ) ≤ E n ∧
      E n ≤ AsymWeights.imax γ n + AsymWeights.qsum γ n)
    (hF : ∀ᶠ n in atTop, AsymWeights.Wbar γ n ≤ F n ∧
      F n ≤ AsymWeights.Wbar γ n + √(Ssum γ n) * (E n - AsymWeights.imax γ n))
    (hR : ∀ n, ∫ ω, |R n ω| ∂μ ≤ (E n - AsymWeights.imax γ n) + EY n)
    (hY : ∀ n, EY n ≤ F n - AsymWeights.Wbar γ n) :
    (fun n => μ[Hs n]) ~[atTop] (fun n => Wt γ n (AsymWeights.Cbar γ n)) ∧
      (fun n => μ[Hs n]) ~[atTop] F ∧
      TendstoInMeasure μ (fun n ω => Hs n ω / μ[Hs n]) atTop (fun _ => 1) := by
  have hcs := AsymWeights.clique_size h2 h3 hE
  have hcw := AsymWeights.clique_weight h2 h3 hE hF
  have hWt : (fun n => Wt γ n (AsymWeights.Cbar γ n)) = fun n => AsymWeights.Wbar γ n :=
    funext fun n => AsymWeights.Wt_Cbar h2 n
  have hECw : F ~[atTop] (fun n => Wt γ n (AsymWeights.Cbar γ n)) := by
    rw [hWt]; exact hcw.2
  exact AsymHalo.central_halo_size h2 h3 _ (Cbar_eventually_nonempty h2 h3)
    (lemmaW_Cbar h2 h3) Hs A B R hdec _ (hn_sub_imax_isBigO h2 h3) hA hAi hB2 hEB hVB hRi
    (fun n => (AsymWeights.imax γ n : ℝ)) (fun n => E n - AsymWeights.imax γ n) EY
    (fun n => F n - AsymWeights.Wbar γ n) hR hY (imax_isBigO h2 h3) hcs.1 hcw.1 F hECw

/-- **Theorem `thm:central-halo-weight`** on the concrete model. Left as
hypotheses: the decomposition `W(∂C_n) = W(∂C̄_n) + R^(w)`, the identity
`E[W(∂C̄_n)] = H(C̄_n)`, the variance bound `Var ≤ w_{h_n+1} E` with
`w_{h_n+1} = (n/(h_n+1))^(1/(γ-1))`, the bound
`E|R^(w)| ≤ (E[W(C_n)] - W(C̄_n)) + E[Y^(w)]` with
`E[Y^(w)] ≤ T (E[W(C_n)] - W(C̄_n))`, `T = (1/S) Σ_{i>h_n} w_i²`, and the
two clique sandwiches; the orders of `w_{h_n+1}` and of `T` are proved here
(`whn_isBigO`, `Tsum_isBigO`). Conclusions: `E[W(∂C_n)]` is asymptotic to the
closed form and to `M(C̄_n)`, and `W(∂C_n)/E[W(∂C_n)] → 1` in probability. -/
theorem central_halo_weight (h2 : 2 < γ) (h3 : γ < 3)
    (HW Wb Rw : ℕ → Ω → ℝ) (hdec : ∀ n ω, HW n ω = Wb n ω + Rw n ω)
    (hWb2 : ∀ n, MemLp (Wb n) 2 μ)
    (hEWb : ∀ n, μ[Wb n] = Hw γ n (AsymWeights.Cbar γ n))
    (hVWb : ∀ n, variance (Wb n) μ ≤ whn γ n * μ[Wb n])
    (hRwi : ∀ n, Integrable (Rw n) μ)
    (E F EYw : ℕ → ℝ)
    (hE : ∀ᶠ n in atTop, (AsymWeights.imax γ n : ℝ) ≤ E n ∧
      E n ≤ AsymWeights.imax γ n + AsymWeights.qsum γ n)
    (hF : ∀ᶠ n in atTop, AsymWeights.Wbar γ n ≤ F n ∧
      F n ≤ AsymWeights.Wbar γ n + √(Ssum γ n) * (E n - AsymWeights.imax γ n))
    (hRw : ∀ n, ∫ ω, |Rw n ω| ∂μ ≤ (F n - AsymWeights.Wbar γ n) + EYw n)
    (hYw : ∀ n, EYw n ≤ Tsum γ n * (F n - AsymWeights.Wbar γ n)) :
    (fun n => μ[HW n]) ~[atTop]
        (fun n : ℕ => Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2)
          * (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) ∧
      (fun n => μ[HW n]) ~[atTop] (fun n => Mval γ n (AsymWeights.Cbar γ n)) ∧
      TendstoInMeasure μ (fun n ω => HW n ω / μ[HW n]) atTop (fun _ => 1) :=
  AsymHalo.central_halo_weight h2 h3 _ (Cbar_eventually_nonempty h2 h3) (lemmaW_Cbar h2 h3)
    HW Wb Rw hdec hWb2 hEWb (whn γ) hVWb (whn_isBigO h2 h3) hRwi
    (fun n => (AsymWeights.imax γ n : ℝ))
    (fun n => F n - AsymWeights.Wbar γ n) EYw (Tsum γ) hRw hYw (Tsum_isBigO h2 h3)
    (imax_isBigO h2 h3)
    (AsymWeights.clique_weight h2 h3 hE hF).1

end central

/-! ### The standing hypotheses of the shell theorems -/

/-- The factor `λ_n` with `W(C̄_n) = λ_n S^(1-δ/2)` (proof of Theorem
`thm:main-shells-martingale`, Part 1). -/
noncomputable def lamW (γ : ℝ) (n : ℕ) : ℝ :=
  AsymWeights.Wbar γ n / Ssum γ n ^ (1 - (γ - 2) / 2)

/-- With `λ_n = lamW`, the seed of the shell recursion is the weight of the
concrete certified clique: `w̄_0 = λ_n S^(1-δ/2) = W(C̄_n)` (for `n ≥ 1`). -/
theorem wbar_zero_eq (h2 : 2 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ChungLuShells.wbar (lamW γ n) (Real.Gamma (3 - γ)) (Ssum γ n) (γ - 2) 0
      = AsymWeights.Wbar γ n := by
  have hS := S_pos (by linarith : (1 : ℝ) < γ) hn
  have hp : 0 < Ssum γ n ^ (1 - (γ - 2) / 2) := Real.rpow_pos_of_pos hS _
  simp only [ChungLuShells.wbar, lamW]
  field_simp

/-- The standing hypotheses of `AsymShells` hold for the concrete model, with
`G = Γ(3-γ)`, `λ_n = lamW` (so `λ_n → 1` is Lemma `lemma:W`) and
`n ≤ S_n ≤ 2 ((γ-1)/(γ-2)) n` eventually (from `S ∼ ((γ-1)/(γ-2)) n`). -/
theorem standing (h2 : 2 < γ) (h3 : γ < 3) :
    AsymShells.Standing γ (Real.Gamma (3 - γ)) 1 (2 * AsymWeights.kap γ)
      (lamW γ) (Ssum γ) where
  h2 := h2
  h3 := h3
  hG := Real.Gamma_pos_of_pos (by linarith)
  ha := one_pos
  hb := by have := AsymWeights.kap_pos h2; positivity
  hlam := by
    have hz : ∀ᶠ n : ℕ in atTop, Ssum γ n ^ ((4 - γ) / 2) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (Real.rpow_pos_of_pos (S_pos (by linarith : (1 : ℝ) < γ) hn) _).ne'
    have h := (isEquivalent_iff_tendsto_one hz).1 (AsymWeights.lemmaW_equiv_S h2 h3)
    have he : (4 - γ) / 2 = 1 - (γ - 2) / 2 := by ring
    rw [he] at h
    exact h
  hS := by
    have hk := AsymWeights.kap_pos h2
    have hz : ∀ᶠ n : ℕ in atTop, AsymWeights.kap γ * n ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    have ht := (isEquivalent_iff_tendsto_one hz).1 (AsymWeights.S_isEquivalent h2)
    filter_upwards [eventually_ge_atTop 1, ht.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with n hn hr
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨by simpa using n_le_S (γ := γ) (n := n) (by linarith), ?_⟩
    have hpos : 0 < AsymWeights.kap γ * n := by positivity
    rw [Pi.div_apply, div_le_iff₀ hpos] at hr
    linarith

/-- **Theorem `thm:main-shells-martingale`, Part 1**, on the concrete model:
for every fixed `k`, `w̄_k ∼ Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2)`, where
`w̄` is the recursion seeded at `w̄_0 = W(C̄_n)`. -/
theorem part1 (h2 : 2 < γ) (h3 : γ < 3) (k : ℕ) :
    (fun n => AsymShells.wb (lamW γ) (Ssum γ) (Real.Gamma (3 - γ)) γ n k) ~[atTop]
      (fun n => AsymShells.cf (Ssum γ) (Real.Gamma (3 - γ)) γ n k) :=
  AsymShells.part1_equiv (standing h2 h3) k

/-- **Theorem `thm:main-shells-uniform`**, uniform closed form, on the concrete
model: `w̄_k = Γ(3-γ)^((1-δ^k)/(1-δ)) S^(1-δ^(k+1)/2) (1 + o(1))` with an
`o(1)` not depending on `k`. -/
theorem closed_form_uniform (h2 : 2 < γ) (h3 : γ < 3) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k,
      |AsymShells.wb (lamW γ) (Ssum γ) (Real.Gamma (3 - γ)) γ n k
          / AsymShells.cf (Ssum γ) (Real.Gamma (3 - γ)) γ n k - 1| ≤ ε :=
  AsymShells.wbar_closed_unif (standing h2 h3)

end AsymModel

end ChungLuShells
