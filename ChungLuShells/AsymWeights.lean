/-
  The asymptotic steps of Sections 2 to 3.1 of the paper: `S`, `x_n`, the
  certified clique (size and weight) and the central clique (size and
  weight).

  Setting: `γ ∈ (2,3)`, `ρ = 1/(γ-1)`, `b = (γ-2)/(γ-1) = 1 - ρ`,
  `κ = (γ-1)/(γ-2)`, `c = ((γ-2)/(γ-1))^((γ-1)/2)`, the weights
  `w_i = (n/i)^ρ` (`HaloAssembly.wt`), `S = Σ w_i` (`HaloAssembly.Ssum`),
  `x_n = n S^(-(γ-1)/2)`, `i_max = ⌊x_n⌋`, `h_n = ⌊x_n²⌋` and
  `W(C̄_n) = Σ_{i ≤ i_max} w_i`.  All limits are along `n : ℕ`, `n → ∞`.

  The probabilistic inputs (the sandwiches `i_max ≤ E|C_n| ≤ i_max + Σ q_i`
  and `W(C̄_n) ≤ E[W(C_n)] ≤ W(C̄_n) + √S (E|C_n| - i_max)`, and the
  pointwise lower bounds `|C_n| ≥ i_max`, `W(C_n) ≥ W(C̄_n)`) are
  hypotheses; the asymptotic calculus and the Markov-inequality law of
  large numbers are proved.
-/
import ChungLuShells.HaloAssembly
import ChungLuShells.CliqueAssembly
import ChungLuShells.Exponents

open Real Filter Asymptotics MeasureTheory Topology

namespace ChungLuShells

namespace AsymWeights

open HaloAssembly CliqueSteps CliqueAssembly

/-! ### Definitions -/

/-- `κ = (γ-1)/(γ-2)`, so that `S ∼ κ n` (`eqn:S`). -/
noncomputable def kap (γ : ℝ) : ℝ := (γ - 1) / (γ - 2)

/-- The constant `c = ((γ-2)/(γ-1))^((γ-1)/2)` of Theorem `thm:mainclique`. -/
noncomputable def ccl (γ : ℝ) : ℝ := ((γ - 2) / (γ - 1)) ^ ((γ - 1) / 2)

/-- `x_n = n S^(-(γ-1)/2)`. -/
noncomputable def xn (γ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * Ssum γ n ^ (-((γ - 1) / 2))

/-- `i_max = ⌊x_n⌋`, the size of the certified clique. -/
noncomputable def imax (γ : ℝ) (n : ℕ) : ℕ := ⌊xn γ n⌋₊

/-- `h_n = ⌊x_n²⌋` (Section `sec:halocentralclique`). -/
noncomputable def hn (γ : ℝ) (n : ℕ) : ℕ := ⌊xn γ n ^ 2⌋₊

/-- The weight of the certified clique, `W(C̄_n) = Σ_{i=1}^{i_max} w_i`. -/
noncomputable def Wbar (γ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (imax γ n), ((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))

/-- The certified clique `C̄_n = {1, …, i_max}` as a set of vertices `Fin n`. -/
noncomputable def Cbar (γ : ℝ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i : ℕ) < imax γ n

/-- The sum bound of `clique_sum_bound`,
`5 + √(32π(γ-1) i_max) + n exp(-i_max/(128(γ-1)))`. -/
noncomputable def Bsum (γ : ℝ) (n : ℕ) : ℝ :=
  5 + √(32 * π * (γ - 1) * imax γ n) + n * exp (-((imax γ n : ℝ) / (128 * (γ - 1))))

/-- `Σ_{i=i_max+1}^{n} q_i`, the upper part of the size sandwich of
Theorem `thm:clique-size`. -/
noncomputable def qsum (γ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (imax γ n + 1) n, qi (xn γ n) (1 / (γ - 1)) (imax γ n) i

/-! ### Generic helpers on sequences -/

section helpers

/-- `n^p → ∞` along `ℕ` for `p > 0`. -/
theorem tendsto_natPow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop

/-- `n^p = o(n^q)` along `ℕ` for `p < q`. -/
theorem natPow_isLittleO {p q : ℝ} (h : p < q) :
    (fun n : ℕ => (n : ℝ) ^ p) =o[atTop] (fun n : ℕ => (n : ℝ) ^ q) := by
  rw [isLittleO_iff_tendsto']
  · have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(q - p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_sub hn']; congr 1; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h (Real.rpow_pos_of_pos hn' q).ne'

/-- Two-sided eventual bounds `c₁ g ≤ f ≤ c₂ g` with `c₁ > 0`, `g ≥ 0` give
`f = Θ(g)`. -/
theorem isTheta_of_bounds {α : Type*} {l : Filter α} {f g : α → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (h : ∀ᶠ n in l, 0 ≤ g n ∧ c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n) :
    f =Θ[l] g := by
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound (1 / c₁) ?_⟩
  · filter_upwards [h] with n ⟨hg, h1, h2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hc₁.le hg).trans h1),
      abs_of_nonneg hg]
    exact h2
  · filter_upwards [h] with n ⟨hg, h1, h2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hc₁.le hg).trans h1),
      abs_of_nonneg hg, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc₁]
    linarith

/-- An eventual bound `|f| ≤ C g` with `g ≥ 0` gives `f = O(g)`. -/
theorem isBigO_of_abs_le {α : Type*} {l : Filter α} {f g : α → ℝ} {C : ℝ}
    (h : ∀ᶠ n in l, 0 ≤ g n ∧ |f n| ≤ C * g n) : f =O[l] g := by
  refine IsBigO.of_bound C ?_
  filter_upwards [h] with n ⟨hg, h1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg]
  exact h1

end helpers

/-! ### The basic two-sided estimates (from `eqn:S-sharp`) -/

section core

variable {γ : ℝ}

theorem kap_pos (h2 : 2 < γ) : 0 < kap γ := div_pos (by linarith) (by linarith)

theorem ccl_pos (h2 : 2 < γ) : 0 < ccl γ :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- `eqn:S-sharp` for `Ssum`: `n^ρ/(γ-2) ≤ κ n - S ≤ κ n^ρ`. -/
theorem deficit_bounds (h2 : 2 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / (γ - 1)) / (γ - 2) ≤ kap γ * n - Ssum γ n ∧
      kap γ * n - Ssum γ n ≤ kap γ * (n : ℝ) ^ (1 / (γ - 1)) := by
  obtain ⟨h1, h2'⟩ := S_sharp h2 n hn
  rw [← Ssum_eq] at h1 h2'
  unfold kap
  constructor <;> linarith

/-- `n^ρ = n^(-b) · n` with `b = (γ-2)/(γ-1)`. -/
theorem rho_eq (h2 : 2 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / (γ - 1)) = (n : ℝ) ^ (-((γ - 2) / (γ - 1))) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : γ - 1 ≠ 0 := by intro h; linarith
  rw [← Real.rpow_add_one hn'.ne']
  congr 1; field_simp; ring

/-- The core estimate, for `n ≥ 1`. With `u = S/(κ n)` and `ε = 1 - u`:
`n^(-b)/(γ-1) ≤ ε ≤ n^(-b)`, `1/κ ≤ u ≤ 1`, `x_n = c n^((3-γ)/2) u^(-(γ-1)/2)`,
and `1 + ((γ-1)/2) ε ≤ u^(-(γ-1)/2) ≤ 1 + κ ε`. -/
theorem core (h2 : 2 < γ) (h3 : γ < 3) {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ 1 / kap γ ≤ u ∧ Ssum γ n = kap γ * n * u ∧
      (n : ℝ) ^ (-((γ - 2) / (γ - 1))) / (γ - 1) ≤ 1 - u ∧
      1 - u ≤ (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ∧
      xn γ n = ccl γ * (n : ℝ) ^ ((3 - γ) / 2) * u ^ (-((γ - 1) / 2)) ∧
      1 + (γ - 1) / 2 * (1 - u) ≤ u ^ (-((γ - 1) / 2)) ∧
      u ^ (-((γ - 1) / 2)) ≤ 1 + kap γ * (1 - u) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk := kap_pos h2
  have hg1 : 0 < γ - 1 := by linarith
  have hg2 : 0 < γ - 2 := by linarith
  have hS : (n : ℝ) ≤ Ssum γ n := n_le_S (by linarith)
  have hSp : 0 < Ssum γ n := lt_of_lt_of_le hn' hS
  obtain ⟨hd1, hd2⟩ := deficit_bounds h2 hn
  have hrho := rho_eq h2 hn
  set u := Ssum γ n / (kap γ * n) with hu
  have hkn : 0 < kap γ * n := mul_pos hk hn'
  have hSu : Ssum γ n = kap γ * n * u := by rw [hu]; field_simp
  have hu0 : 0 < u := div_pos hSp hkn
  have hk1 : kap γ * (γ - 2) = γ - 1 := by unfold kap; field_simp
  set m := (n : ℝ) ^ (-((γ - 2) / (γ - 1))) with hm
  have hmpos : 0 < m := Real.rpow_pos_of_pos hn' _
  -- `1 - u = (κ n - S)/(κ n)`
  have heps : 1 - u = (kap γ * n - Ssum γ n) / (kap γ * n) := by
    rw [hu]; field_simp
  have he1 : m / (γ - 1) ≤ 1 - u := by
    rw [heps, le_div_iff₀ hkn]
    calc m / (γ - 1) * (kap γ * n) = m * n / (γ - 2) := by
          rw [← hk1]; field_simp
      _ ≤ _ := by rw [← hrho]; exact hd1
  have he2 : 1 - u ≤ m := by
    rw [heps, div_le_iff₀ hkn]
    calc kap γ * n - Ssum γ n ≤ kap γ * (n : ℝ) ^ (1 / (γ - 1)) := hd2
      _ = m * (kap γ * n) := by rw [hrho]; ring
  have hu1 : u ≤ 1 := by
    have : 0 ≤ m / (γ - 1) := by positivity
    linarith
  have hku : 1 / kap γ ≤ u := by
    rw [hu, div_le_div_iff₀ hk hkn]; nlinarith
  refine ⟨u, hu0, hu1, hku, hSu, he1, he2, ?_, ?_, ?_⟩
  · -- `x_n = c n^e u^(-a)`
    have hc : ccl γ = kap γ ^ (-((γ - 1) / 2)) := by
      unfold ccl kap
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hne : (n : ℝ) ^ ((3 - γ) / 2) = n * (n : ℝ) ^ (-((γ - 1) / 2)) := by
      rw [mul_comm, ← Real.rpow_add_one hn'.ne']; congr 1; ring
    rw [xn, hSu, Real.mul_rpow hkn.le hu0.le, Real.mul_rpow hk.le hn'.le, hc, hne]
    ring
  · -- lower bound via Bernoulli
    set a := (γ - 1) / 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := by rw [ha]; linarith
    have hB : u ^ a ≤ 1 - a * (1 - u) := by
      have := rpow_one_add_le_one_add_mul_self (s := -(1 - u)) (by linarith) ha0 ha1
      rw [show 1 + -(1 - u) = u by ring] at this
      linarith
    have hpos : 0 < u ^ a := Real.rpow_pos_of_pos hu0 a
    rw [Real.rpow_neg hu0.le, ← one_div, le_div_iff₀ hpos]
    have hε : 0 ≤ a * (1 - u) := mul_nonneg ha0 (by linarith)
    nlinarith
  · have hku' : 1 ≤ u * kap γ := (div_le_iff₀ hk).mp hku
    calc u ^ (-((γ - 1) / 2)) ≤ u ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
      _ = u⁻¹ := Real.rpow_neg_one u
      _ ≤ 1 + kap γ * (1 - u) := by
          rw [inv_eq_one_div, div_le_iff₀ hu0]
          nlinarith

/-- Explicit form of the correction to `x_n`, for `n ≥ 1`: with
`D = x_n - c n^((3-γ)/2)`, `(c/2) n^((3-γ)/2 - b) ≤ D ≤ c κ n^((3-γ)/2 - b)`;
also `c n^((3-γ)/2) ≤ x_n ≤ c(1+κ) n^((3-γ)/2)` and
`n^(-b)/2 ≤ x_n/(c n^((3-γ)/2)) - 1 ≤ κ n^(-b)`. -/
theorem xn_bounds (h2 : 2 < γ) (h3 : γ < 3) {n : ℕ} (hn : 1 ≤ n) :
    ccl γ / 2 * (n : ℝ) ^ ((3 - γ) / 2 - (γ - 2) / (γ - 1)) ≤
        xn γ n - ccl γ * (n : ℝ) ^ ((3 - γ) / 2) ∧
      xn γ n - ccl γ * (n : ℝ) ^ ((3 - γ) / 2) ≤
        ccl γ * kap γ * (n : ℝ) ^ ((3 - γ) / 2 - (γ - 2) / (γ - 1)) ∧
      ccl γ * (n : ℝ) ^ ((3 - γ) / 2) ≤ xn γ n ∧
      xn γ n ≤ ccl γ * (1 + kap γ) * (n : ℝ) ^ ((3 - γ) / 2) ∧
      (n : ℝ) ^ (-((γ - 2) / (γ - 1))) / 2 ≤ xn γ n / (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) - 1 ∧
      xn γ n / (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) - 1 ≤
        kap γ * (n : ℝ) ^ (-((γ - 2) / (γ - 1))) := by
  obtain ⟨u, hu0, hu1, hku, -, he1, he2, hx, hl, hr⟩ := core h2 h3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk := kap_pos h2
  have hc := ccl_pos h2
  have hg1 : 0 < γ - 1 := by linarith
  set m := (n : ℝ) ^ (-((γ - 2) / (γ - 1))) with hm
  set N := (n : ℝ) ^ ((3 - γ) / 2) with hN
  have hNpos : 0 < N := Real.rpow_pos_of_pos hn' _
  have hNm : (n : ℝ) ^ ((3 - γ) / 2 - (γ - 2) / (γ - 1)) = N * m := by
    rw [hN, hm, ← Real.rpow_add hn']; ring_nf
  set v := u ^ (-((γ - 1) / 2)) with hv
  have hcN : 0 < ccl γ * N := mul_pos hc hNpos
  have hD : xn γ n - ccl γ * N = ccl γ * N * (v - 1) := by rw [hx]; ring
  have hR : xn γ n / (ccl γ * N) - 1 = v - 1 := by rw [hx]; field_simp
  -- `v - 1 ∈ [m/2, κ m]`
  have hv1 : m / 2 ≤ v - 1 := by
    have : (γ - 1) / 2 * (m / (γ - 1)) = m / 2 := by field_simp
    nlinarith
  have hv2 : v - 1 ≤ kap γ * m := by nlinarith
  have hm0 : 0 < m := Real.rpow_pos_of_pos hn' _
  have hε1 : 1 - u ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD, hNm]
    have := mul_le_mul_of_nonneg_left hv1 hcN.le
    nlinarith
  · rw [hD, hNm]
    have := mul_le_mul_of_nonneg_left hv2 hcN.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left hv1 hcN.le
    nlinarith
  · have h' : v ≤ 1 + kap γ := by nlinarith
    have := mul_le_mul_of_nonneg_left h' hcN.le
    rw [hx]; nlinarith
  · rw [hR]; exact hv1
  · rw [hR]; exact hv2

end core

/-! ### `S` and `x_n` (passages around `eqn:S` and `eqn:S-sharp`) -/

section Sx

variable {γ : ℝ}

/-- Text after `eqn:S-sharp`: the deficit of `S` is of exact order `w_max`,
`(γ-1)/(γ-2) n - S = Θ(n^(1/(γ-1)))`. -/
theorem S_deficit_isTheta (h2 : 2 < γ) :
    (fun n : ℕ => kap γ * n - Ssum γ n) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (1 / (γ - 1))) := by
  refine isTheta_of_bounds (c₁ := 1 / (γ - 2)) (c₂ := kap γ) (by
    have : 0 < γ - 2 := by linarith
    positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨h1, h2'⟩ := deficit_bounds h2 hn
  refine ⟨by positivity, by rw [one_div_mul_eq_div]; exact h1, h2'⟩

/-- Text after `eqn:S-sharp`: `S = (γ-1)/(γ-2) n (1 - Θ(n^(-b)))` with
`b = (γ-2)/(γ-1)`, i.e. `1 - S/((γ-1)/(γ-2) n) = Θ(n^(-b))`. -/
theorem S_relative_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => 1 - Ssum γ n / (kap γ * n)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-((γ - 2) / (γ - 1)))) := by
  refine isTheta_of_bounds (c₁ := 1 / (γ - 1)) (c₂ := 1) (by
    have : 0 < γ - 1 := by linarith
    positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨u, -, -, -, hSu, he1, he2, -⟩ := core h2 h3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : Ssum γ n / (kap γ * n) = u := by
    rw [hSu]; field_simp [(kap_pos h2).ne', hn'.ne']
  rw [hu]
  refine ⟨Real.rpow_nonneg hn'.le _, by rw [one_div_mul_eq_div]; exact he1, by linarith⟩

/-- Equation `eqn:S` (and `eq:main-formulas`): `S ∼ (γ-1)/(γ-2) n`. -/
theorem S_isEquivalent (h2 : 2 < γ) :
    (fun n : ℕ => Ssum γ n) ~[atTop] (fun n : ℕ => kap γ * n) := by
  have hk := kap_pos h2
  have hg1 : 1 / (γ - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h1 : (fun n : ℕ => Ssum γ n - kap γ * n) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 / (γ - 1))) := by
    have := (S_deficit_isTheta h2).isBigO.neg_left
    refine this.congr_left fun n => ?_
    ring
  have h2' : (fun n : ℕ => (n : ℝ) ^ (1 / (γ - 1))) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    simpa using natPow_isLittleO hg1
  have h3 : (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => kap γ * n) :=
    isBigO_self_const_mul' hk.ne'.isUnit _ _
  exact (h1.trans_isLittleO h2').trans_isBigO h3

/-- Text after `eqn:S-sharp`: `x_n = c n^((3-γ)/2) (1 + Θ(n^(-b)))`, i.e.
`x_n/(c n^((3-γ)/2)) - 1 = Θ(n^(-b))`, `b = (γ-2)/(γ-1)`. -/
theorem xn_relative_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => xn γ n / (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) - 1) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-((γ - 2) / (γ - 1)))) := by
  refine isTheta_of_bounds (c₁ := 1 / 2) (c₂ := kap γ) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, -, -, h5, h6⟩ := xn_bounds h2 h3 hn
  exact ⟨Real.rpow_nonneg hn'.le _, by rw [one_div_mul_eq_div]; exact h5, h6⟩

/-- Text after `eqn:S-sharp`: "the correction cannot be dropped inside the
floor: it is an absolute error of order `n^((3-γ)/2 - (γ-2)/(γ-1))`", i.e.
`x_n - c n^((3-γ)/2) = Θ(n^((3-γ)/2 - (γ-2)/(γ-1)))`. -/
theorem xn_correction_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => xn γ n - ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2 - (γ - 2) / (γ - 1))) := by
  refine isTheta_of_bounds (c₁ := ccl γ / 2) (c₂ := ccl γ * kap γ)
    (by have := ccl_pos h2; positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h5, h6, -⟩ := xn_bounds h2 h3 hn
  exact ⟨Real.rpow_nonneg hn'.le _, h5, h6⟩

/-- Text after `eqn:S-sharp`: for `γ ∈ (2, 1+√2)`, the idealized value
`⌊c n^((3-γ)/2)⌋` (obtained replacing `S` by `(γ-1)/(γ-2) n`) never
exceeds `|C̄_n| = ⌊x_n⌋` and undercounts it by a number of vertices that
tends to infinity.  (The numerical example `γ = 2.1`, `n = 10^6`,
`134` vs `159`, is not formalized.) -/
theorem idealized_undercount (h2 : 2 < γ) (h3 : γ < 1 + √2) :
    (∀ n : ℕ, 1 ≤ n → ⌊ccl γ * (n : ℝ) ^ ((3 - γ) / 2)⌋₊ ≤ imax γ n) ∧
      Tendsto (fun n : ℕ => (imax γ n : ℝ) - ⌊ccl γ * (n : ℝ) ^ ((3 - γ) / 2)⌋₊)
        atTop atTop := by
  have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3' : γ < 3 := by linarith
  have hc := ccl_pos h2
  have hexp : 0 < (3 - γ) / 2 - (γ - 2) / (γ - 1) :=
    (sharp_exponent_pos_iff (by linarith)).mpr ((quad_neg_iff h2).mpr h3)
  constructor
  · intro n hn
    exact Nat.floor_le_floor (xn_bounds h2 h3' hn).2.2.1
  · have hT : Tendsto (fun n : ℕ => ccl γ / 2 *
        (n : ℝ) ^ ((3 - γ) / 2 - (γ - 2) / (γ - 1)) + (-1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_natPow hexp).const_mul_atTop (by positivity))
    refine tendsto_atTop_mono' _ ?_ hT
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h5, -, h7, -⟩ := xn_bounds h2 h3' hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx0 : 0 ≤ xn γ n := (mul_nonneg hc.le (Real.rpow_nonneg hn'.le _)).trans h7
    have hfl1 : xn γ n < imax γ n + 1 := Nat.lt_floor_add_one _
    have hfl2 : (⌊ccl γ * (n : ℝ) ^ ((3 - γ) / 2)⌋₊ : ℝ) ≤ ccl γ * (n : ℝ) ^ ((3 - γ) / 2) :=
      Nat.floor_le (mul_nonneg hc.le (Real.rpow_nonneg hn'.le _))
    linarith

end Sx


/-! ### Theorem `thm:mainclique` and `h_n` -/

section mainclique

variable {γ : ℝ}

theorem xn_nonneg (h2 : 2 < γ) (n : ℕ) : 0 ≤ xn γ n :=
  mul_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg ((Nat.cast_nonneg n).trans (n_le_S (by linarith))) _)

/-- `i_max ≤ x_n < i_max + 1`. -/
theorem imax_le_xn (h2 : 2 < γ) (n : ℕ) :
    (imax γ n : ℝ) ≤ xn γ n ∧ xn γ n < imax γ n + 1 :=
  ⟨Nat.floor_le (xn_nonneg h2 n), Nat.lt_floor_add_one _⟩

/-- `x_n ∼ c n^((3-γ)/2)` (text after `eqn:S-sharp`). -/
theorem xn_isEquivalent (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => xn γ n) ~[atTop] (fun n : ℕ => ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) := by
  have hb : 0 < (γ - 2) / (γ - 1) := div_pos (by linarith) (by linarith)
  have h1 := (xn_correction_isTheta h2 h3).isBigO
  have h2' := natPow_isLittleO (p := (3 - γ) / 2 - (γ - 2) / (γ - 1)) (q := (3 - γ) / 2)
    (by linarith)
  exact (h1.trans_isLittleO h2').trans_isBigO (isBigO_self_const_mul' (ccl_pos h2).ne'.isUnit _ _)

/-- `x_n = Θ(n^((3-γ)/2))`. -/
theorem xn_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => xn γ n) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)) := by
  refine isTheta_of_bounds (c₁ := ccl γ) (c₂ := ccl γ * (1 + kap γ)) (ccl_pos h2) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, h7, h8, -⟩ := xn_bounds h2 h3 hn
  exact ⟨Real.rpow_nonneg hn'.le _, h7, h8⟩

/-- Text before Theorem `thm:mainclique`: "taking the integer part adds a
relative error of order `1/x_n = Θ(n^(-(3-γ)/2))`": `1/x_n = Θ(n^(-(3-γ)/2))`
and `(x_n - ⌊x_n⌋)/x_n = O(n^(-(3-γ)/2))`. -/
theorem floor_relative_error (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => 1 / xn γ n) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (-((3 - γ) / 2))) ∧
      (fun n : ℕ => (xn γ n - imax γ n) / xn γ n) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-((3 - γ) / 2))) := by
  have hc := ccl_pos h2
  have hk := kap_pos h2
  have hT : (fun n : ℕ => 1 / xn γ n) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (-((3 - γ) / 2))) := by
    refine isTheta_of_bounds (c₁ := 1 / (ccl γ * (1 + kap γ))) (c₂ := 1 / ccl γ)
      (by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨-, -, h7, h8, -⟩ := xn_bounds h2 h3 hn
    have hN : 0 < (n : ℝ) ^ ((3 - γ) / 2) := Real.rpow_pos_of_pos hn' _
    have hcN : 0 < ccl γ * (n : ℝ) ^ ((3 - γ) / 2) := mul_pos hc hN
    rw [Real.rpow_neg hn'.le]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [← one_div, div_mul_div_comm, one_mul, mul_assoc]
      exact one_div_le_one_div_of_le (lt_of_lt_of_le hcN h7) (by linarith)
    · rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le hcN h7
  refine ⟨hT, ?_⟩
  refine IsBigO.trans ?_ hT.isBigO
  refine isBigO_of_abs_le (C := 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, h7, -⟩ := xn_bounds h2 h3 hn
  have hx : 0 < xn γ n := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hn' _)) h7
  obtain ⟨hl, hr⟩ := imax_le_xn h2 n
  refine ⟨by positivity, ?_⟩
  rw [one_mul, abs_of_nonneg (div_nonneg (by linarith) hx.le)]
  exact div_le_div_of_nonneg_right (by linarith) hx.le

/-- Theorem `thm:mainclique`, first equality:
`|C̄_n| = ⌊n S^(-(γ-1)/2)⌋ = c n^((3-γ)/2) (1 + O(n^(-min{(γ-2)/(γ-1), (3-γ)/2})))`. -/
theorem imax_relative_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (imax γ n : ℝ) / (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-min ((γ - 2) / (γ - 1)) ((3 - γ) / 2))) := by
  have hc := ccl_pos h2
  have hk := kap_pos h2
  refine isBigO_of_abs_le (C := 1 / ccl γ + kap γ) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨-, -, -, -, h5, h6⟩ := xn_bounds h2 h3 hn
  obtain ⟨hl, hr⟩ := imax_le_xn h2 n
  set N := (n : ℝ) ^ ((3 - γ) / 2) with hN
  have hNpos : 0 < N := Real.rpow_pos_of_pos hn' _
  have hcN : 0 < ccl γ * N := mul_pos hc hNpos
  set P := (n : ℝ) ^ (-min ((γ - 2) / (γ - 1)) ((3 - γ) / 2)) with hP
  have hPb : (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ≤ P :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by simp)
  have hPe : 1 / N ≤ P := by
    rw [hN, one_div, ← Real.rpow_neg hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by
      have := min_le_right ((γ - 2) / (γ - 1)) ((3 - γ) / 2); linarith)
  refine ⟨Real.rpow_nonneg hn'.le _, ?_⟩
  have hsplit : (imax γ n : ℝ) / (ccl γ * N) - 1 =
      (xn γ n / (ccl γ * N) - 1) - (xn γ n - imax γ n) / (ccl γ * N) := by
    field_simp; ring
  have hfrac : 0 ≤ (xn γ n - imax γ n) / (ccl γ * N) := div_nonneg (by linarith) hcN.le
  have hfrac2 : (xn γ n - imax γ n) / (ccl γ * N) ≤ 1 / ccl γ * (1 / N) := by
    rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) hcN.le
  have hm0 : 0 ≤ (n : ℝ) ^ (-((γ - 2) / (γ - 1))) := Real.rpow_nonneg hn'.le _
  rw [hsplit, abs_le]
  have e1 : 1 / ccl γ * (1 / N) ≤ 1 / ccl γ * P :=
    mul_le_mul_of_nonneg_left hPe (by positivity)
  have e2 : kap γ * (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ≤ kap γ * P :=
    mul_le_mul_of_nonneg_left hPb hk.le
  constructor <;> nlinarith

/-- Theorem `thm:mainclique`: `|C̄_n| = Θ(n^((3-γ)/2))`. -/
theorem imax_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (imax γ n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)) := by
  have hc := ccl_pos h2
  refine isTheta_of_bounds (c₁ := ccl γ / 2) (c₂ := ccl γ * (1 + kap γ)) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natPow (by linarith : (0 : ℝ) < (3 - γ) / 2)).eventually_ge_atTop (2 / ccl γ)]
    with n hn hbig
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, h7, h8, -⟩ := xn_bounds h2 h3 hn
  obtain ⟨hl, hr⟩ := imax_le_xn h2 n
  have : 2 ≤ ccl γ * (n : ℝ) ^ ((3 - γ) / 2) := by
    rw [div_le_iff₀ hc] at hbig; linarith
  exact ⟨Real.rpow_nonneg hn'.le _, by linarith, by linarith⟩

/-- Theorem `thm:mainclique`: `|C̄_n| = o(√n)`. -/
theorem imax_isLittleO_sqrt (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (imax γ n : ℝ)) =o[atTop] (fun n : ℕ => √(n : ℝ)) := by
  have h := (imax_isTheta h2 h3).isBigO.trans_isLittleO
    (natPow_isLittleO (p := (3 - γ) / 2) (q := 1 / 2) (by linarith))
  simpa [Real.sqrt_eq_rpow] using h

/-- Theorem `thm:mainclique` (and Theorem `thm:clique-size`):
`i_max ∼ c n^((3-γ)/2)`. -/
theorem imax_isEquivalent (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (imax γ n : ℝ)) ~[atTop] (fun n : ℕ => ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) := by
  have hmin : 0 < min ((γ - 2) / (γ - 1)) ((3 - γ) / 2) :=
    lt_min (div_pos (by linarith) (by linarith)) (by linarith)
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-min ((γ - 2) / (γ - 1)) ((3 - γ) / 2)))
      atTop (𝓝 0) := (tendsto_rpow_neg_atTop hmin).comp tendsto_natCast_atTop_atTop
  have h1 := ((imax_relative_isBigO h2 h3).trans_tendsto h0).add_const 1
  simp only [sub_add_cancel, zero_add] at h1
  exact isEquivalent_of_tendsto_one h1

/-- `i_max → ∞`. -/
theorem imax_tendsto (h2 : 2 < γ) (h3 : γ < 3) :
    Tendsto (fun n : ℕ => (imax γ n : ℝ)) atTop atTop :=
  (imax_isEquivalent h2 h3).symm.tendsto_atTop
    ((tendsto_natPow (by linarith : (0 : ℝ) < (3 - γ) / 2)).const_mul_atTop (ccl_pos h2))

/-- **Theorem `thm:mainclique`** (asymptotic part), for `γ ∈ (2,3)`:
`|C̄_n| = ⌊n S^(-(γ-1)/2)⌋ = c n^((3-γ)/2) (1 + O(n^(-min{(γ-2)/(γ-1), (3-γ)/2})))
= Θ(n^((3-γ)/2)) = o(√n)`, with `c = ((γ-2)/(γ-1))^((γ-1)/2)`; in particular
`|C̄_n| ∼ c n^((3-γ)/2)`. -/
theorem mainclique (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (imax γ n : ℝ) / (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) - 1) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (-min ((γ - 2) / (γ - 1)) ((3 - γ) / 2))) ∧
      (fun n : ℕ => (imax γ n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)) ∧
      (fun n : ℕ => (imax γ n : ℝ)) =o[atTop] (fun n : ℕ => √(n : ℝ)) ∧
      (fun n : ℕ => (imax γ n : ℝ)) ~[atTop] (fun n : ℕ => ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) :=
  ⟨imax_relative_isBigO h2 h3, imax_isTheta h2 h3, imax_isLittleO_sqrt h2 h3,
    imax_isEquivalent h2 h3⟩

/-- Section `sec:halocentralclique`: `h_n = ⌊x_n²⌋ = Θ(n^(3-γ))`. -/
theorem hn_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => (hn γ n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ (3 - γ)) := by
  have hc := ccl_pos h2
  have hk := kap_pos h2
  refine isTheta_of_bounds (c₁ := ccl γ ^ 2 / 2) (c₂ := (ccl γ * (1 + kap γ)) ^ 2)
    (by positivity) ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natPow (by linarith : (0 : ℝ) < 3 - γ)).eventually_ge_atTop (2 / ccl γ ^ 2)]
    with n hn' hbig
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  obtain ⟨-, -, h7, h8, -⟩ := xn_bounds h2 h3 hn'
  have hsq : ((n : ℝ) ^ ((3 - γ) / 2)) ^ 2 = (n : ℝ) ^ (3 - γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hN : 0 ≤ (n : ℝ) ^ ((3 - γ) / 2) := Real.rpow_nonneg hn0.le _
  have hlo : (ccl γ) ^ 2 * (n : ℝ) ^ (3 - γ) ≤ xn γ n ^ 2 := by
    rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h7 2
  have hhi : xn γ n ^ 2 ≤ (ccl γ * (1 + kap γ)) ^ 2 * (n : ℝ) ^ (3 - γ) := by
    rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ (xn_nonneg h2 n) h8 2
  have hf1 : (hn γ n : ℝ) ≤ xn γ n ^ 2 := Nat.floor_le (sq_nonneg _)
  have hf2 : xn γ n ^ 2 < hn γ n + 1 := Nat.lt_floor_add_one _
  have : 2 ≤ ccl γ ^ 2 * (n : ℝ) ^ (3 - γ) := by
    rw [div_le_iff₀ (by positivity)] at hbig; linarith
  exact ⟨Real.rpow_nonneg hn0.le _, by linarith, by linarith⟩

end mainclique

/-! ### Lemma `lemma:W` and its corollaries -/

section lemmaW

variable {γ : ℝ}

/-- `i_max ≤ n` (since `S ≥ n`), so `C̄_n` is a set of vertices. -/
theorem imax_le_n (h2 : 2 < γ) (n : ℕ) : imax γ n ≤ n := by
  have hx : xn γ n ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [xn]
    · have hS : (1 : ℝ) ≤ Ssum γ n :=
        le_trans (by exact_mod_cast hn) (n_le_S (by linarith))
      have : Ssum γ n ^ (-((γ - 1) / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hS (by linarith)
      unfold xn
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have : (imax γ n : ℝ) ≤ n := (imax_le_xn h2 n).1.trans hx
  exact_mod_cast this

/-- `W(C̄_n)` as defined here is the weight `Wt γ n C̄_n` of the certified
clique `C̄_n = {1, …, i_max}` (vertices `Fin n`). -/
theorem Wt_Cbar (h2 : 2 < γ) (n : ℕ) : Wt γ n (Cbar γ n) = Wbar γ n := by
  have hle := imax_le_n h2 n
  rw [Wt, Cbar, Finset.sum_filter]
  simp only [wt]
  refine (Fin.sum_univ_eq_sum_range (fun i => if i < imax γ n then
    ((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1)) else 0) n).trans ?_
  rw [← Finset.sum_filter, Wbar]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- `W(C̄_n) = n^ρ Σ_{i=1}^{i_max} i^(-ρ)`. -/
theorem Wbar_eq (n : ℕ) :
    Wbar γ n = (n : ℝ) ^ (1 / (γ - 1)) *
      ∑ i ∈ Finset.range (imax γ n), ((i : ℝ) + 1) ^ (-(1 / (γ - 1))) := by
  rw [Wbar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv]

/-- Proof of Lemma `lemma:W`, first step:
`Σ_{i=1}^{i_max} i^(-ρ) ∼ i_max^(1-ρ)/(1-ρ) = κ i_max^b`. -/
theorem sum_isEquivalent (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => ∑ i ∈ Finset.range (imax γ n), ((i : ℝ) + 1) ^ (-(1 / (γ - 1)))) ~[atTop]
      (fun n : ℕ => kap γ * (imax γ n : ℝ) ^ ((γ - 2) / (γ - 1))) := by
  have hg1 : 0 < γ - 1 := by linarith
  have hb : 0 < (γ - 2) / (γ - 1) := div_pos (by linarith) hg1
  have hρ0 : 0 < 1 / (γ - 1) := by positivity
  have hρ1 : 1 / (γ - 1) < 1 := by rw [div_lt_one hg1]; linarith
  have hk := kap_pos h2
  have hT : Tendsto (fun n : ℕ => kap γ * (imax γ n : ℝ) ^ ((γ - 2) / (γ - 1))) atTop atTop :=
    ((tendsto_rpow_atTop hb).comp (imax_tendsto h2 h3)).const_mul_atTop hk
  have h1 : (fun n : ℕ => ∑ i ∈ Finset.range (imax γ n), ((i : ℝ) + 1) ^ (-(1 / (γ - 1))) -
      kap γ * (imax γ n : ℝ) ^ ((γ - 2) / (γ - 1))) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    refine isBigO_of_abs_le (C := kap γ + 1) ?_
    filter_upwards [(imax_tendsto h2 h3).eventually_ge_atTop 1] with n hn
    have hn' : 1 ≤ imax γ n := by exact_mod_cast hn
    obtain ⟨hlo, hhi⟩ := sum_rpow_neg_bounds hρ0 (imax γ n) hn'
    rw [integral_rpow_neg_eq hρ1] at hlo hhi
    have h1ρ : 1 - 1 / (γ - 1) = (γ - 2) / (γ - 1) := by field_simp; ring
    have hkey : ((imax γ n : ℝ) ^ (1 - 1 / (γ - 1)) - 1) / (1 - 1 / (γ - 1)) =
        kap γ * (imax γ n : ℝ) ^ ((γ - 2) / (γ - 1)) - kap γ := by
      rw [h1ρ, kap]; field_simp
    rw [hkey] at hlo hhi
    refine ⟨zero_le_one, ?_⟩
    rw [abs_le]; constructor <;> linarith
  have h2' : (fun _ : ℕ => (1 : ℝ)) =o[atTop]
      (fun n : ℕ => kap γ * (imax γ n : ℝ) ^ ((γ - 2) / (γ - 1))) :=
    (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp hT)
  exact h1.trans_isLittleO h2'

/-- **Lemma `lemma:W`**: `W(C̄_n) = Σ_{i ≤ i_max} w_i ∼ ((γ-1)/(γ-2) n)^((4-γ)/2)`. -/
theorem lemmaW_equiv_n (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => Wbar γ n) ~[atTop] (fun n : ℕ => (kap γ * n) ^ ((4 - γ) / 2)) := by
  have hg1 : 0 < γ - 1 := by linarith
  have hg2 : 0 < γ - 2 := by linarith
  have hk := kap_pos h2
  have hc := ccl_pos h2
  set b := (γ - 2) / (γ - 1) with hb
  -- `i_max^b ∼ (c n^e)^b`
  have hI : (fun n : ℕ => (imax γ n : ℝ) ^ b) ~[atTop]
      (fun n : ℕ => (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) ^ b) :=
    (imax_isEquivalent h2 h3).rpow (fun n => by positivity)
  have hS := sum_isEquivalent h2 h3
  have hW : (fun n : ℕ => Wbar γ n) ~[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 / (γ - 1)) * (kap γ * (ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) ^ b)) := by
    have := (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ (1 / (γ - 1)))).mul
      (hS.trans ((IsEquivalent.refl (u := fun _ : ℕ => kap γ)).mul hI))
    refine IsEquivalent.congr_left this (Eventually.of_forall fun n => ?_)
    simp only [Pi.mul_apply]
    rw [Wbar_eq]
  refine hW.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  -- the algebra of Lemma `lemma:W`: the exponent identity of `lemmaW_exponent`
  -- (re-derived as `hexp`) and the constant `lemmaW_constant`
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := h0.le
  have hcb : ccl γ ^ b = ((γ - 2) / (γ - 1)) ^ ((γ - 2) / 2) := by
    rw [ccl, ← Real.rpow_mul (by positivity)]; congr 1; rw [hb]; field_simp
  have hconst := lemmaW_constant h2 h3
  have hexp : 1 / (γ - 1) + (3 - γ) / 2 * b = (4 - γ) / 2 := by
    rw [hb]; field_simp; ring
  rw [Real.mul_rpow hc.le (by positivity), hcb, ← Real.rpow_mul hn0,
    Real.mul_rpow hk.le hn0, kap]
  rw [kap] at hk
  calc (n : ℝ) ^ (1 / (γ - 1)) * ((γ - 1) / (γ - 2) *
        (((γ - 2) / (γ - 1)) ^ ((γ - 2) / 2) * (n : ℝ) ^ ((3 - γ) / 2 * b)))
      = (((γ - 2) / (γ - 1)) ^ ((γ - 2) / 2) * ((γ - 1) / (γ - 2))) *
        ((n : ℝ) ^ (1 / (γ - 1)) * (n : ℝ) ^ ((3 - γ) / 2 * b)) := by ring
    _ = _ := by
      rw [hconst, ← Real.rpow_add h0, hexp]

/-- **Lemma `lemma:W`**: `W(C̄_n) ∼ S^((4-γ)/2)`. -/
theorem lemmaW_equiv_S (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => Wbar γ n) ~[atTop] (fun n : ℕ => Ssum γ n ^ ((4 - γ) / 2)) := by
  have hk := kap_pos h2
  have hS : (fun n : ℕ => Ssum γ n ^ ((4 - γ) / 2)) ~[atTop]
      (fun n : ℕ => (kap γ * n) ^ ((4 - γ) / 2)) :=
    (S_isEquivalent h2).rpow (fun n => mul_nonneg hk.le (Nat.cast_nonneg n))
  exact (lemmaW_equiv_n h2 h3).trans hS.symm

/-- `(κ n)^(p-1) → 0` for `p < 1`. -/
theorem kn_pow_tendsto_zero (h2 : 2 < γ) {p : ℝ} (hp : p < 1) :
    Tendsto (fun n : ℕ => (kap γ * n) ^ p / (kap γ * n)) atTop (𝓝 0) := by
  have hk := kap_pos h2
  have hT : Tendsto (fun n : ℕ => kap γ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hk
  have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - p)).comp hT
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < kap γ * n := mul_pos hk (by exact_mod_cast hn)
  simp only [Function.comp]
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring

/-- **Lemma `lemma:W`**, consequence: `W(C̄_n)/S → 0`. -/
theorem lemmaW_div_S_tendsto (h2 : 2 < γ) (h3 : γ < 3) :
    Tendsto (fun n : ℕ => Wbar γ n / Ssum γ n) atTop (𝓝 0) := by
  have h := (lemmaW_equiv_n h2 h3).div (S_isEquivalent h2)
  exact h.symm.tendsto_nhds (kn_pow_tendsto_zero h2 (by linarith))

/-- `W(C̄_n) = Θ(n^((4-γ)/2))` (used in Theorem `thm:clique-weight` and
Corollary `cor:certified-halo-weight`). -/
theorem lemmaW_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => Wbar γ n) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((4 - γ) / 2)) := by
  have hk := kap_pos h2
  refine (lemmaW_equiv_n h2 h3).isTheta.trans ?_
  have : (fun n : ℕ => (kap γ * n) ^ ((4 - γ) / 2)) =
      (fun n : ℕ => kap γ ^ ((4 - γ) / 2) * (n : ℝ) ^ ((4 - γ) / 2)) := by
    funext n; rw [Real.mul_rpow hk.le (Nat.cast_nonneg n)]
  rw [this]
  exact (isTheta_const_mul_left (Real.rpow_pos_of_pos hk _).ne').mpr (isTheta_refl _ _)

/-- Proof of Corollary `cor:certified-halo-weight` (condition of Remark
`rem:whaloweight-hyp`): `w_max = n^(1/(γ-1)) = o(W(C̄_n))`, because
`1/(γ-1) < (4-γ)/2` for `γ ∈ (2,3)`. -/
theorem wmax_isLittleO_Wbar (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => wmax γ n) =o[atTop] (fun n : ℕ => Wbar γ n) := by
  have hg1 : 0 < γ - 1 := by linarith
  have hlt : 1 / (γ - 1) < (4 - γ) / 2 := by
    rw [div_lt_div_iff₀ hg1 (by norm_num)]; nlinarith
  exact (natPow_isLittleO hlt).trans_isBigO (lemmaW_isTheta h2 h3).symm.isBigO

/-- Corollary `cor:certified-halo-weight`, closed form:
`Γ(3-γ) S (W(C̄_n)/S)^(γ-2) ∼ Γ(3-γ) ((γ-1)/(γ-2) n)^(1-(γ-2)²/2)`
(the asymptotic step "from `W(C̄_n) ∼ S^((4-γ)/2)` and `eqn:S`"). -/
theorem certified_halo_weight_closed (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => Real.Gamma (3 - γ) * (Ssum γ n * (Wbar γ n / Ssum γ n) ^ (γ - 2))) ~[atTop]
      (fun n : ℕ => Real.Gamma (3 - γ) * (kap γ * n) ^ (1 - (γ - 2) ^ 2 / 2)) := by
  have hk := kap_pos h2
  have hS := S_isEquivalent h2
  have hR : (fun n : ℕ => (Wbar γ n / Ssum γ n) ^ (γ - 2)) ~[atTop]
      (fun n : ℕ => ((kap γ * n) ^ ((4 - γ) / 2) / (kap γ * n)) ^ (γ - 2)) :=
    ((lemmaW_equiv_n h2 h3).div hS).rpow (fun n => div_nonneg
      (Real.rpow_nonneg (mul_nonneg hk.le (Nat.cast_nonneg n)) _)
      (mul_nonneg hk.le (Nat.cast_nonneg n)))
  have h := (IsEquivalent.refl (u := fun _ : ℕ => Real.Gamma (3 - γ))).mul (hS.mul hR)
  refine h.congr_right ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < kap γ * n := mul_pos hk (by exact_mod_cast hn)
  simp only [Pi.mul_apply]
  congr 1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos, ← Real.rpow_mul hpos.le]
  conv_lhs => arg 1; rw [← Real.rpow_one (kap γ * n)]
  rw [← Real.rpow_add hpos]; congr 1; ring

end lemmaW

/-! ### A generic law of large numbers via Markov's inequality -/

section lln

/-- The Markov-inequality law of large numbers used in the proofs of
Theorems `thm:clique-size` and `thm:clique-weight`: if `X_n ≥ a_n` almost
surely, `X_n` is integrable, `a_n > 0` eventually and `E[X_n]/a_n → 1`,
then `X_n/E[X_n] → 1` in probability. -/
theorem tendstoInMeasure_div_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (hint : ∀ n, Integrable (X n) μ) (hlow : ∀ n, ∀ᵐ ω ∂μ, a n ≤ X n ω)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hlim : Tendsto (fun n => (∫ ω, X n ω ∂μ) / a n) atTop (𝓝 1)) :
    TendstoInMeasure μ (fun n ω => X n ω / ∫ ω', X n ω' ∂μ) atTop (fun _ => 1) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set m : ℕ → ℝ := fun n => ∫ ω, X n ω ∂μ with hm
  have hma : ∀ n, a n ≤ m n := fun n => by
    have := integral_mono_ae (integrable_const (a n)) (hint n) (hlow n)
    simpa using this
  have h1 : Tendsto (fun n => a n / m n) atTop (𝓝 1) := by
    have := hlim.inv₀ one_ne_zero
    simp only [inv_one] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp [m, inv_div]
  have hB : Tendsto (fun n => 2 / ε * (1 - a n / m n)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    simpa using this.const_mul (2 / ε)
  have hev : ∀ᶠ n in atTop, 1 - ε / 2 ≤ a n / m n :=
    h1.eventually (le_mem_nhds (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hB) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev, hpos] with n hb ha
  have hmpos : 0 < m n := lt_of_lt_of_le ha (hma n)
  have hgap : m n - a n ≤ ε / 2 * m n := by
    have := mul_le_mul_of_nonneg_right hb hmpos.le
    rw [div_mul_cancel₀ _ hmpos.ne'] at this
    linarith
  -- the event is contained (a.s.) in `{ε m/2 ≤ X - a}`
  have hsub : {ω | ε ≤ dist (X n ω / m n) 1} ≤ᵐ[μ] {ω | ε * m n / 2 ≤ X n ω - a n} := by
    filter_upwards [hlow n] with ω hω hmem
    simp only [Real.dist_eq] at hmem ⊢
    have hman := hma n
    have hεm0 : 0 ≤ ε * m n := by positivity
    have heq : X n ω / m n - 1 = (X n ω - m n) / m n := by field_simp
    rw [heq, abs_div, abs_of_pos hmpos, le_div_iff₀ hmpos] at hmem
    rcases le_total (X n ω) (m n) with h | h
    · rw [abs_of_nonpos (by linarith)] at hmem; nlinarith
    · rw [abs_of_nonneg (by linarith)] at hmem; nlinarith
  -- Markov's inequality
  have hY0 : 0 ≤ᵐ[μ] fun ω => X n ω - a n := by
    filter_upwards [hlow n] with ω hω; simp only [Pi.zero_apply]; linarith
  have hYint : Integrable (fun ω => X n ω - a n) μ := (hint n).sub (integrable_const _)
  have hYE : ∫ ω, (X n ω - a n) ∂μ = m n - a n := by
    rw [integral_sub (hint n) (integrable_const _)]; simp [m]
  have hmk := mul_meas_ge_le_integral_of_nonneg hY0 hYint (ε * m n / 2)
  rw [hYE] at hmk
  have hεm : 0 < ε * m n / 2 := by positivity
  have hreal : μ.real {ω | ε * m n / 2 ≤ X n ω - a n} ≤ 2 / ε * (1 - a n / m n) := by
    rw [← le_div_iff₀' hεm] at hmk
    refine hmk.trans (le_of_eq ?_)
    field_simp
  calc μ {ω | ε ≤ dist (X n ω / m n) 1} ≤ μ {ω | ε * m n / 2 ≤ X n ω - a n} :=
        measure_mono_ae hsub
    _ = ENNReal.ofReal (μ.real {ω | ε * m n / 2 ≤ X n ω - a n}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (2 / ε * (1 - a n / m n)) := ENNReal.ofReal_le_ofReal hreal

end lln

/-! ### Theorem `thm:clique-size` -/

section cliqueSize

variable {γ : ℝ}

/-- Eventually `(c/2) n^((3-γ)/2) ≤ i_max ≤ c(1+κ) n^((3-γ)/2)`. -/
theorem imax_bounds_eventually (h2 : 2 < γ) (h3 : γ < 3) :
    ∀ᶠ n : ℕ in atTop, ccl γ / 2 * (n : ℝ) ^ ((3 - γ) / 2) ≤ imax γ n ∧
      (imax γ n : ℝ) ≤ ccl γ * (1 + kap γ) * (n : ℝ) ^ ((3 - γ) / 2) := by
  have hc := ccl_pos h2
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natPow (by linarith : (0 : ℝ) < (3 - γ) / 2)).eventually_ge_atTop (2 / ccl γ)]
    with n hn hbig
  obtain ⟨-, -, h7, h8, -⟩ := xn_bounds h2 h3 hn
  obtain ⟨hl, hr⟩ := imax_le_xn h2 n
  have : 2 ≤ ccl γ * (n : ℝ) ^ ((3 - γ) / 2) := by
    rw [div_le_iff₀ hc] at hbig; linarith
  exact ⟨by linarith, by linarith⟩

/-- Proof of Theorem `thm:clique-size`: "`t_0 ≤ i_max ≤ n - i_max` eventually"
(for every fixed `t_0`), so that the hypotheses `6 ≤ i_max`, `2 i_max ≤ n` of
`clique_sum_bound` hold for `n` large. -/
theorem clique_hyps_eventually (h2 : 2 < γ) (h3 : γ < 3) (t₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, t₀ ≤ imax γ n ∧ 2 * imax γ n ≤ n := by
  have hlo := (imax_isTheta h2 h3).isBigO.trans_isLittleO
    (natPow_isLittleO (p := (3 - γ) / 2) (q := 1) (by linarith))
  filter_upwards [(imax_tendsto h2 h3).eventually_ge_atTop (t₀ : ℝ),
    hlo.def (by norm_num : (0 : ℝ) < 1 / 2)] with n ht hh
  refine ⟨by exact_mod_cast ht, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)] at hh
  have : ((2 * imax γ n : ℕ) : ℝ) ≤ n := by push_cast; linarith
  exact_mod_cast this

/-- Proof of Theorem `thm:clique-size`, fourth term of `eq:exp-clique-ub`:
`n exp(-i_max/(128(γ-1))) → 0`, because `i_max` grows like a positive power
of `n`. -/
theorem tail_tendsto_zero (h2 : 2 < γ) (h3 : γ < 3) :
    Tendsto (fun n : ℕ => (n : ℝ) * exp (-((imax γ n : ℝ) / (128 * (γ - 1))))) atTop (𝓝 0) := by
  have hc := ccl_pos h2
  have hg1 : 0 < γ - 1 := by linarith
  set e := (3 - γ) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  set k := ccl γ / 2 / (128 * (γ - 1)) with hk
  have hk0 : 0 < k := by positivity
  have hg : Tendsto (fun n : ℕ => ((n : ℝ) ^ e) ^ e⁻¹ * exp (-k * (n : ℝ) ^ e)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero e⁻¹ k hk0).comp (tendsto_natPow he0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [imax_bounds_eventually h2 h3] with n ⟨hlo, _⟩
  rw [Real.rpow_rpow_inv (Nat.cast_nonneg n) he0.ne']
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg n)
  rw [hk, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact hlo

/-- Proof of Theorem `thm:clique-size`: the bound of `clique_sum_bound` is
`O(√i_max)`. -/
theorem Bsum_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => Bsum γ n) =O[atTop] (fun n : ℕ => √(imax γ n : ℝ)) := by
  have hg1 : 0 < γ - 1 := by linarith
  refine isBigO_of_abs_le (C := 6 + √(32 * π * (γ - 1))) ?_
  filter_upwards [(imax_tendsto h2 h3).eventually_ge_atTop 1,
    (tail_tendsto_zero h2 h3).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n h1 ht
  have hs1 : 1 ≤ √(imax γ n : ℝ) := Real.one_le_sqrt.mpr h1
  have hsq : √(32 * π * (γ - 1) * imax γ n) = √(32 * π * (γ - 1)) * √(imax γ n : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hB0 : 0 ≤ Bsum γ n := by unfold Bsum; positivity
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [abs_of_nonneg hB0, Bsum, hsq]
  nlinarith [Real.sqrt_nonneg (32 * π * (γ - 1))]

/-- Proof of Theorem `thm:clique-size`: eventually
`0 ≤ Σ_{i=i_max+1}^n q_i ≤ 5 + √(32π(γ-1) i_max) + n exp(-i_max/(128(γ-1)))`. -/
theorem qsum_le_Bsum (h2 : 2 < γ) (h3 : γ < 3) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ qsum γ n ∧ qsum γ n ≤ Bsum γ n := by
  filter_upwards [clique_hyps_eventually h2 h3 6] with n ⟨h6, hn⟩
  exact ⟨Finset.sum_nonneg fun i _ => (qi_mem_unit _ _ _ _).1,
    clique_sum_bound (by linarith) rfl h6 hn⟩

/-- `√x = o(x)` as `x → ∞`. -/
theorem sqrt_isLittleO_self : (fun x : ℝ => √x) =o[atTop] (fun x : ℝ => x) := by
  rw [isLittleO_iff_tendsto']
  · refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards with x
    simp [Real.sqrt_div_self']
  · filter_upwards [eventually_gt_atTop 0] with x hx h
    exact absurd h hx.ne'

/-- **Theorem `thm:clique-size`** (asymptotic part). Let `E(n)` be any real
sequence with `i_max ≤ E(n) ≤ i_max + Σ_{i=i_max+1}^n q_i` for `n` large
(in the paper `E(n) = E|C_n|`; this sandwich, from `eq:exp-clique`,
`eq:clique-prob-ub` and `eq:pij`, is the probabilistic input). Then
`E(n) - i_max = O(√i_max)` (`eq:clique-sandwich`), and
`E(n) ∼ i_max ∼ n S^(-(γ-1)/2) ∼ c n^((3-γ)/2)`. -/
theorem clique_size (h2 : 2 < γ) (h3 : γ < 3) {E : ℕ → ℝ}
    (hE : ∀ᶠ n in atTop, (imax γ n : ℝ) ≤ E n ∧ E n ≤ imax γ n + qsum γ n) :
    (fun n => E n - imax γ n) =O[atTop] (fun n => √(imax γ n : ℝ)) ∧
      (fun n => E n) ~[atTop] (fun n => (imax γ n : ℝ)) ∧
      (fun n => E n) ~[atTop] (fun n => xn γ n) ∧
      (fun n => E n) ~[atTop] (fun n : ℕ => ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) := by
  have hO : (fun n => E n - imax γ n) =O[atTop] (fun n => √(imax γ n : ℝ)) := by
    refine IsBigO.trans ?_ (Bsum_isBigO h2 h3)
    refine isBigO_of_abs_le (C := 1) ?_
    filter_upwards [hE, qsum_le_Bsum h2 h3] with n ⟨h1, h2'⟩ ⟨h3', h4⟩
    refine ⟨h3'.trans h4, ?_⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  have hE1 : (fun n => E n) ~[atTop] (fun n => (imax γ n : ℝ)) :=
    hO.trans_isLittleO (sqrt_isLittleO_self.comp_tendsto (imax_tendsto h2 h3))
  have hI := imax_isEquivalent h2 h3
  have hX := xn_isEquivalent h2 h3
  exact ⟨hO, hE1, hE1.trans (hI.trans hX.symm), hE1.trans hI⟩

/-- **Theorem `thm:clique-size`**, law of large numbers:
`|C_n|/E|C_n| → 1` in probability.  Model-specific inputs (hypotheses): the
random size `X n` of the central clique is integrable, `X n ≥ i_max`
almost surely (the first `i_max` vertices form a clique, `eq:C>imax`), and
`E[X n] ≤ i_max + Σ_{i=i_max+1}^n q_i` for `n` large. -/
theorem clique_size_lln (h2 : 2 < γ) (h3 : γ < 3) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hint : ∀ n, Integrable (X n) μ) (hlow : ∀ n, ∀ᵐ ω ∂μ, (imax γ n : ℝ) ≤ X n ω)
    (hup : ∀ᶠ n in atTop, ∫ ω, X n ω ∂μ ≤ imax γ n + qsum γ n) :
    TendstoInMeasure μ (fun n ω => X n ω / ∫ ω', X n ω' ∂μ) atTop (fun _ => 1) := by
  have hlowE : ∀ n, (imax γ n : ℝ) ≤ ∫ ω, X n ω ∂μ := fun n => by
    have := integral_mono_ae (integrable_const _) (hint n) (hlow n)
    simpa using this
  have hE := (clique_size h2 h3 (E := fun n => ∫ ω, X n ω ∂μ)
    (hup.mono fun n hn => ⟨hlowE n, hn⟩)).2.1
  have hpos := (imax_tendsto h2 h3).eventually_gt_atTop 0
  exact tendstoInMeasure_div_integral X _ hint hlow hpos
    ((isEquivalent_iff_tendsto_one (hpos.mono fun n hn => hn.ne')).mp hE)

end cliqueSize

/-! ### Theorem `thm:clique-weight` -/

section cliqueWeight

variable {γ : ℝ}

/-- Proof of Theorem `thm:clique-weight`: `√(S i_max) = Θ(n^((5-γ)/4))`. -/
theorem sqrt_S_imax_isTheta (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => √(Ssum γ n * imax γ n)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 - γ) / 4)) := by
  have hc := ccl_pos h2
  have hk := kap_pos h2
  refine isTheta_of_bounds (c₁ := √(ccl γ / 2)) (c₂ := √(kap γ * (ccl γ * (1 + kap γ))))
    (Real.sqrt_pos.mpr (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1, imax_bounds_eventually h2 h3] with n hn ⟨hlo, hhi⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS1 : (n : ℝ) ≤ Ssum γ n := n_le_S (by linarith)
  have hS2 : Ssum γ n ≤ kap γ * n := by
    have := (deficit_bounds h2 hn).1
    have : 0 ≤ (n : ℝ) ^ (1 / (γ - 1)) / (γ - 2) := by
      have : 0 < γ - 2 := by linarith
      positivity
    linarith
  set P := (n : ℝ) ^ ((5 - γ) / 4) with hP
  set N := (n : ℝ) ^ ((3 - γ) / 2) with hN
  have hP0 : 0 ≤ P := Real.rpow_nonneg hn'.le _
  have hN0 : 0 ≤ N := Real.rpow_nonneg hn'.le _
  have hPsq : P ^ 2 = n * N := by
    rw [hP, hN, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, mul_comm (n : ℝ),
      ← Real.rpow_add_one hn'.ne']
    norm_num; ring_nf
  have hI0 : (0 : ℝ) ≤ imax γ n := Nat.cast_nonneg _
  refine ⟨hP0, ?_, ?_⟩
  · have hle : ccl γ / 2 * P ^ 2 ≤ Ssum γ n * imax γ n := by
      rw [hPsq]
      calc ccl γ / 2 * (n * N) = n * (ccl γ / 2 * N) := by ring
        _ ≤ Ssum γ n * imax γ n := mul_le_mul hS1 hlo (by positivity) (by linarith)
    calc √(ccl γ / 2) * P = √(ccl γ / 2 * P ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hP0]
      _ ≤ _ := Real.sqrt_le_sqrt hle
  · have hle : Ssum γ n * imax γ n ≤ kap γ * (ccl γ * (1 + kap γ)) * P ^ 2 := by
      rw [hPsq]
      calc Ssum γ n * imax γ n ≤ (kap γ * n) * (ccl γ * (1 + kap γ) * N) :=
            mul_le_mul hS2 hhi hI0 (by positivity)
        _ = _ := by ring
    calc √(Ssum γ n * imax γ n) ≤ √(kap γ * (ccl γ * (1 + kap γ)) * P ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hP0]

/-- Proof of Theorem `thm:clique-weight`: `√(S i_max) = o(W(C̄_n))`, since
`(4-γ)/2 - (5-γ)/4 = (3-γ)/4 > 0`. -/
theorem sqrt_S_imax_isLittleO_Wbar (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n : ℕ => √(Ssum γ n * imax γ n)) =o[atTop] (fun n : ℕ => Wbar γ n) :=
  ((sqrt_S_imax_isTheta h2 h3).isBigO.trans_isLittleO
    (natPow_isLittleO (p := (5 - γ) / 4) (q := (4 - γ) / 2) (by linarith))).trans_isBigO
    (lemmaW_isTheta h2 h3).symm.isBigO

/-- **Theorem `thm:clique-weight`** (asymptotic part). Let `E(n)` satisfy the
size sandwich of Theorem `thm:clique-size` and let `F(n)` (in the paper
`E[W(C_n)]`) satisfy `W(C̄_n) ≤ F(n) ≤ W(C̄_n) + √S (E(n) - i_max)` for `n`
large (the probabilistic input, from `w_i ≤ √S` for `i > i_max`). Then
`F(n) - W(C̄_n) = O(√(S i_max))` (`eq:clique-weight-sandwich`) and
`F(n) ∼ W(C̄_n)`. -/
theorem clique_weight (h2 : 2 < γ) (h3 : γ < 3) {E F : ℕ → ℝ}
    (hE : ∀ᶠ n in atTop, (imax γ n : ℝ) ≤ E n ∧ E n ≤ imax γ n + qsum γ n)
    (hF : ∀ᶠ n in atTop, Wbar γ n ≤ F n ∧ F n ≤ Wbar γ n + √(Ssum γ n) * (E n - imax γ n)) :
    (fun n => F n - Wbar γ n) =O[atTop] (fun n => √(Ssum γ n * imax γ n)) ∧
      (fun n => F n) ~[atTop] (fun n => Wbar γ n) := by
  have hO1 := (clique_size h2 h3 hE).1
  have hO2 : (fun n => √(Ssum γ n) * (E n - imax γ n)) =O[atTop]
      (fun n => √(Ssum γ n * imax γ n)) := by
    have := (isBigO_refl (fun n => √(Ssum γ n)) atTop).mul hO1
    refine this.congr_right fun n => ?_
    rw [Real.sqrt_mul (le_trans (Nat.cast_nonneg n) (n_le_S (by linarith)))]
  have hO : (fun n => F n - Wbar γ n) =O[atTop] (fun n => √(Ssum γ n * imax γ n)) := by
    refine IsBigO.trans ?_ hO2
    refine isBigO_of_abs_le (C := 1) ?_
    filter_upwards [hF] with n ⟨h1, h2'⟩
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  exact ⟨hO, hO.trans_isLittleO (sqrt_S_imax_isLittleO_Wbar h2 h3)⟩

/-- `W(C̄_n) > 0` for `n` large. -/
theorem Wbar_pos_eventually (h2 : 2 < γ) (h3 : γ < 3) : ∀ᶠ n : ℕ in atTop, 0 < Wbar γ n := by
  filter_upwards [clique_hyps_eventually h2 h3 1] with n ⟨h1, h2'⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))

/-- **Theorem `thm:clique-weight`**, law of large numbers:
`W(C_n)/E[W(C_n)] → 1` in probability.  Model-specific inputs (hypotheses):
`E(n)` satisfies the size sandwich, the random weight `Y n` of the central
clique is integrable, `Y n ≥ W(C̄_n)` almost surely, and
`E[Y n] ≤ W(C̄_n) + √S (E(n) - i_max)` for `n` large. -/
theorem clique_weight_lln (h2 : 2 < γ) (h3 : γ < 3) {E : ℕ → ℝ}
    (hE : ∀ᶠ n in atTop, (imax γ n : ℝ) ≤ E n ∧ E n ≤ imax γ n + qsum γ n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hint : ∀ n, Integrable (Y n) μ)
    (hlow : ∀ n, ∀ᵐ ω ∂μ, Wbar γ n ≤ Y n ω)
    (hup : ∀ᶠ n in atTop, ∫ ω, Y n ω ∂μ ≤ Wbar γ n + √(Ssum γ n) * (E n - imax γ n)) :
    TendstoInMeasure μ (fun n ω => Y n ω / ∫ ω', Y n ω' ∂μ) atTop (fun _ => 1) := by
  have hlowE : ∀ n, Wbar γ n ≤ ∫ ω, Y n ω ∂μ := fun n => by
    have := integral_mono_ae (integrable_const _) (hint n) (hlow n)
    simpa using this
  have hW := (clique_weight h2 h3 hE (F := fun n => ∫ ω, Y n ω ∂μ)
    (hup.mono fun n hn => ⟨hlowE n, hn⟩)).2
  have hpos := Wbar_pos_eventually h2 h3
  exact tendstoInMeasure_div_integral Y _ hint hlow hpos
    ((isEquivalent_iff_tendsto_one (hpos.mono fun n hn => hn.ne')).mp hW)

end cliqueWeight

end AsymWeights

end ChungLuShells
