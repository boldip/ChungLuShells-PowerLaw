/-
  Asymptotic steps of Section `sec:harmonic` (harmonic centrality) and of
  the appendix proof of Lemma `lem:distance-upper`.

  Probabilistic model.  For every `n` we have a law `μ n` on a common
  sample space `Ω` (each `μ n` is a probability measure); an event
  sequence `E : ℕ → Set Ω` holds *with high probability* (`WHP`) when
  `μ n (E n)ᶜ → 0`.  No measurability is needed for this definition (we
  use the outer measure of the complement); for measurable events it is
  equivalent to `μ n (E n) → 1` (`whp_iff_tendsto_one`).

  Imported results (van der Hofstad's Theorem 4.23, Section 6.4,
  Proposition 6.13, Corollary 2.20) and the probabilistic statements of
  the paper (Corollary `cor:ball-small`, Lemma `lem:distance-upper`
  when used as an input) appear as explicit `WHP` hypotheses; every
  limit, `o(·)` and counting argument around them is proved here.
-/
import Mathlib
import ChungLuShells.CentralSteps
import ChungLuShells.Harmonic

open Filter Topology MeasureTheory Finset Real
open scoped ENNReal

namespace ChungLuShells

namespace AsymHarmonic

/-! ## Events with high probability -/

section WHP

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An event sequence holds with high probability if the probability of
its complement tends to `0`. -/
def WHP (μ : ℕ → Measure Ω) (E : ℕ → Set Ω) : Prop :=
  Tendsto (fun n => μ n (E n)ᶜ) atTop (𝓝 0)

variable {μ : ℕ → Measure Ω}

/-- For measurable events and probability measures, `WHP` is the usual
`P(E_n) → 1`. -/
theorem whp_iff_tendsto_one [∀ n, IsProbabilityMeasure (μ n)] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) :
    WHP μ E ↔ Tendsto (fun n => μ n (E n)) atTop (𝓝 1) := by
  unfold WHP
  have h : ∀ n, μ n (E n)ᶜ = 1 - μ n (E n) := fun n => prob_compl_eq_one_sub (hE n)
  simp_rw [h]
  constructor
  · intro h0
    have : Tendsto (fun n => 1 - (1 - μ n (E n))) atTop (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
    simp only [tsub_zero] at this
    refine this.congr fun n => ?_
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
  · intro h1
    have : Tendsto (fun n => 1 - μ n (E n)) atTop (𝓝 (1 - 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    simpa using this

/-- `WHP` is monotone: if `E n ⊆ F n` for all large `n`, then `WHP E`
implies `WHP F`. -/
theorem WHP.mono {E F : ℕ → Set Ω} (hE : WHP μ E) (h : ∀ᶠ n in atTop, E n ⊆ F n) :
    WHP μ F := by
  unfold WHP at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono (Set.compl_subset_compl.2 hn)

/-- An event sequence that is eventually certain (a deterministic
statement true for `n` large) holds with high probability. -/
theorem whp_of_eventually_univ {E : ℕ → Set Ω} (h : ∀ᶠ n in atTop, E n = Set.univ) :
    WHP μ E := by
  unfold WHP
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  simp [hn]

/-- The intersection of two event sequences holding with high
probability holds with high probability (union bound on the
complements). -/
theorem WHP.inter {E F : ℕ → Set Ω} (hE : WHP μ E) (hF : WHP μ F) :
    WHP μ (fun n => E n ∩ F n) := by
  unfold WHP at *
  have hs : Tendsto (fun n => μ n (E n)ᶜ + μ n (F n)ᶜ) atTop (𝓝 0) := by
    simpa using hE.add hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => zero_le) fun n => ?_
  simp only [Set.compl_inter]
  exact measure_union_le _ _

/-- Finite intersections: if each of finitely many event sequences
holds with high probability, so does their intersection. -/
theorem whp_biInter {ι : Type*} (s : Finset ι) {E : ι → ℕ → Set Ω}
    (hE : ∀ i ∈ s, WHP μ (E i)) : WHP μ (fun n => ⋂ i ∈ s, E i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact whp_of_eventually_univ (Eventually.of_forall fun n => by simp)
  | insert a s ha ih =>
    have h1 := hE a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hE i (Finset.mem_insert_of_mem hi)
    refine (h1.inter h2).mono (Eventually.of_forall fun n => ?_)
    intro ω hω
    simp only [Set.mem_inter_iff, Set.mem_iInter] at hω ⊢
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact hω.1
    · exact hω.2 i hi'

/-- A characterization through `limsup ≤ θ` for every `θ`: if for every
`θ > 0` eventually `μ n (E n)ᶜ ≤ θ`, then `WHP E`.  This is how
"for every `ε' > 0`, with probability at least `1 - ε'` for `n` large"
statements are turned into `WHP` ones. -/
theorem whp_of_forall_eventually_le {E : ℕ → Set Ω}
    (h : ∀ θ : ℝ≥0∞, 0 < θ → ∀ᶠ n in atTop, μ n (E n)ᶜ ≤ θ) : WHP μ E :=
  ENNReal.tendsto_nhds_zero.2 h

/-! ### Diagonal sequences -/

/-- Diagonal extraction for a double sequence: if `a k n → 0` as
`n → ∞` for every fixed `k`, then there is `k(n) → ∞` with
`a (k n) n → 0`. -/
theorem exists_diagonal_tendsto_zero (a : ℕ → ℕ → ℝ≥0∞)
    (ha : ∀ k, Tendsto (a k) atTop (𝓝 0)) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ Tendsto (fun n => a (κ n) n) atTop (𝓝 0) := by
  classical
  -- `N k`: from where on `a k n ≤ 1/(k+1)`
  have hN : ∀ k, ∃ N, ∀ n ≥ N, a k n ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    have hpos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ := by
      simp [ENNReal.inv_pos]
    exact eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (ha k) _ hpos)
  choose N hN using hN
  let P : ℕ → ℕ → Prop := fun n k => ∀ j ≤ k, N j ≤ n
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  -- `P n K` holds for `n` large
  have hPK : ∀ K, ∀ n, K ≤ n → (∀ j ≤ K, N j ≤ n) → K ≤ κ n := fun K n hKn hP =>
    Nat.le_findGreatest hKn hP
  have hlarge : ∀ K, ∃ n0, ∀ n ≥ n0, K ≤ n ∧ ∀ j ≤ K, N j ≤ n := by
    intro K
    refine ⟨K + ∑ j ∈ Finset.range (K + 1), N j, fun n hn => ⟨by omega, fun j hj => ?_⟩⟩
    have : N j ≤ ∑ j ∈ Finset.range (K + 1), N j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  refine ⟨κ, ?_, ?_⟩
  · refine tendsto_atTop_atTop.2 fun K => ?_
    obtain ⟨n0, hn0⟩ := hlarge K
    exact ⟨n0, fun n hn => hPK K n (hn0 n hn).1 (hn0 n hn).2⟩
  · refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
    obtain ⟨K, hK⟩ := ENNReal.exists_inv_nat_lt hθ.ne'
    obtain ⟨n0, hn0⟩ := hlarge K
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hP0 : P n 0 := fun j hj => by
      have := (hn0 n hn).2 j (by omega : j ≤ K); omega
    have hspec : P n (κ n) := Nat.findGreatest_spec (Nat.zero_le n) hP0
    have hKk : K ≤ κ n := hPK K n (hn0 n hn).1 (hn0 n hn).2
    calc a (κ n) n ≤ ((κ n : ℝ≥0∞) + 1)⁻¹ := hN (κ n) n (hspec (κ n) le_rfl)
      _ ≤ (K : ℝ≥0∞)⁻¹ := by
          apply ENNReal.inv_le_inv.2
          calc (K : ℝ≥0∞) ≤ κ n := by exact_mod_cast hKk
            _ ≤ κ n + 1 := le_self_add
      _ ≤ θ := hK.le

/-- Proof of Lemma `lem:distance-upper`, "letting `ε' → 0` along a
diagonal sequence", in generic form: let `E ε n` be events monotone in
the parameter `ε` (`ε ≤ ε'` gives `E ε n ⊆ E ε' n`), each holding with
high probability for every fixed `ε > 0`.  Then there is a sequence
`ε_n > 0`, `ε_n → 0`, such that `E ε_n n` holds with high probability. -/
theorem whp_diagonal {E : ℝ → ℕ → Set Ω}
    (hE : ∀ ε, 0 < ε → WHP μ (E ε)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      WHP μ (fun n => E (ε n) n) := by
  obtain ⟨κ, hκ, hdiag⟩ := exists_diagonal_tendsto_zero
    (fun k n => μ n (E (1 / ((k : ℝ) + 1)) n)ᶜ)
    (fun k => hE _ (by positivity))
  refine ⟨fun n => 1 / ((κ n : ℝ) + 1), fun n => by positivity, ?_, hdiag⟩
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hκ

/-- A version of `whp_diagonal` for counts: if `X n ≤ ε n` with high
probability for every fixed `ε > 0` (that is, `X = o_P(n)`), then
`X n ≤ ε_n n` with high probability for some deterministic `ε_n → 0`. -/
theorem whp_diagonal_count (X : ℕ → Ω → ℝ)
    (hX : ∀ ε, 0 < ε → WHP μ (fun n => {ω | X n ω ≤ ε * n})) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      WHP μ (fun n => {ω | X n ω ≤ ε n * n}) :=
  whp_diagonal (E := fun ε n => {ω | X n ω ≤ ε * n}) hX

end WHP

/-! ## The exhaustion index `s_max` -/

/-- The exhaustion index `s_max = log log n / |log(γ-2)|`
(equation `eqn:smax`). -/
noncomputable def sMax (γ n : ℝ) : ℝ := Real.log (Real.log n) / |Real.log (γ - 2)|

/-- For `2 < γ < 3`, `|log(γ-2)| > 0`. -/
theorem abs_log_gamma_pos {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) : 0 < |Real.log (γ - 2)| :=
  abs_pos.2 (Real.log_neg (by linarith) (by linarith)).ne

/-- Equation `eqn:smax`: `s_max → ∞` as `n → ∞` (for `2 < γ < 3`). -/
theorem sMax_tendsto_atTop {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    Tendsto (fun n : ℕ => sMax γ n) atTop atTop := by
  unfold sMax
  exact (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).atTop_div_const (abs_log_gamma_pos h2 h3)

/-! ## Proof of Lemma `lem:distance-upper` (appendix) -/

section DistanceUpper

/-- Proof of Lemma `lem:distance-upper`, "Few vertices of `NR_n(w)` are
far from `Giant_n`": with `k_n = ⌊(1+ε)s_max⌋` and
`k'_n = ⌈(1+ε/2)s_max⌉`, for every fixed `r` we have `r + k'_n ≤ k_n`
for `n` large (any sequence `M n → ∞` in place of `s_max`). -/
theorem kn_eventually {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) :
    ∀ᶠ n in atTop, r + ⌈(1 + ε / 2) * M n⌉₊ ≤ ⌊(1 + ε) * M n⌋₊ := by
  filter_upwards [hM.eventually_ge_atTop (2 * (r + 1) / ε), hM.eventually_ge_atTop 0]
    with n hn h0
  apply Nat.le_floor
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (1 + ε / 2) * M n by positivity)
  have : 2 * ((r : ℝ) + 1) ≤ ε * M n := by
    rw [div_le_iff₀ hε] at hn; linarith
  push_cast
  linarith

/-- Proof of Lemma `lem:distance-upper`, hypotheses, condition (6.4.1)
"uniformly in `n` and `1 ≤ x ≤ n^β'`": for `1 < γ < 3` and
`β' < 1/(γ-1)`, there is `N` such that for every `n ≥ N` and every
`1 ≤ x ≤ n^β'`, the empirical tail of the weights `w_i = (n/i)^(1/(γ-1))`
satisfies `[1-F_n](x) ≥ x^(1-γ)/2` (so `c_1 = 1/2`). -/
theorem tail_lower_uniform {γ β' : ℝ} (h1 : 1 < γ) (hβ : β' < 1 / (γ - 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ (n : ℝ) ^ β' →
      x ^ (1 - γ) / 2 ≤
        (((Finset.Icc 1 n).filter
          (fun i : ℕ => x < ((n : ℝ) / i) ^ (1 / (γ - 1)))).card : ℝ) / n := by
  have hθ : β' * (γ - 1) < 1 := by
    have hg : 0 < γ - 1 := by linarith
    rwa [lt_div_iff₀ hg] at hβ
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β' * (γ - 1))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hn hn1 x hx hxn
  have hnpos : 0 < n := hn1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [ChungLuShells.tail_count_eq hx h1]
  have hq0 : 0 ≤ x ^ (1 - γ) := Real.rpow_nonneg (by linarith) _
  have hb := (ChungLuShells.tail_fraction_bounds hnpos hq0).1
  have hl := (ChungLuShells.tail_lower_on_range h1 hβ hnr hx hxn).1
  have hh := ChungLuShells.tail_half_of_large (by linarith) hl hn
  linarith

/-- Proof of Lemma `lem:distance-upper`, hypotheses: the matching upper
bound `[1-F_n](x) ≤ x^(1-γ)`, valid for every `n ≥ 1` and `x ≥ 1`. -/
theorem tail_upper {γ : ℝ} (h1 : 1 < γ) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 ≤ x) :
    (((Finset.Icc 1 n).filter
          (fun i : ℕ => x < ((n : ℝ) / i) ^ (1 / (γ - 1)))).card : ℝ) / n
      ≤ x ^ (1 - γ) := by
  rw [ChungLuShells.tail_count_eq hx h1]
  exact (ChungLuShells.tail_fraction_bounds hn (Real.rpow_nonneg (by linarith) _)).2

/-- Proof of Lemma `lem:distance-upper`, "Giant-weight vertices lie in
the certified clique": if `S_n ≤ K n` for all `n` (here `K` is a
constant, e.g. `(γ-1)/(γ-2)`) and `β' > 1/2`, then for `n` large
`√S_n ≤ n^β'`, hence every vertex of weight `≥ n^β'` has weight
`≥ √S_n`. -/
theorem giant_weight_certified_eventually {S : ℕ → ℝ} {K β' : ℝ} (hβ : 1 / 2 < β')
    (hSK : ∀ n : ℕ, S n ≤ K * n) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, (n : ℝ) ^ β' ≤ w → √(S n) ≤ w := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * β' - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop K, eventually_ge_atTop 1] with n hK hn w hw
  exact ChungLuShells.giant_subset_certified
    (ChungLuShells.sqrt_S_le_npow (by exact_mod_cast hn) (hSK n) hK) hw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}

/-- Proof of Lemma `lem:distance-upper`, "Summing the conditional bound
over the `n` vertices and applying Markov's inequality": if the
(nonnegative) count `Z r n` satisfies, for every `θ > 0`, some `r` with
`E[Z r n] ≤ θ n` for `n` large (the double limit "first `n → ∞`, then
`r → ∞`" of the chain (6.4.29)-(6.4.34), imported), then for every
`ε' > 0` there is `r` with `P[Z r n > ε' n] ≤ ε'` for `n` large. -/
theorem markov_step (Z : ℕ → ℕ → Ω → ℝ)
    (hmeas : ∀ r n, AEMeasurable (fun ω => ENNReal.ofReal (Z r n ω)) (μ n))
    (hexp : ∀ θ : ℝ, 0 < θ → ∃ r, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ENNReal.ofReal (Z r n ω) ∂(μ n) ≤ ENNReal.ofReal (θ * n)) :
    ∀ ε' : ℝ, 0 < ε' → ∃ r, ∀ᶠ n : ℕ in atTop,
      μ n {ω | ε' * n < Z r n ω} ≤ ENNReal.ofReal ε' := by
  intro ε' hε'
  obtain ⟨r, hr⟩ := hexp (ε' ^ 2) (by positivity)
  refine ⟨r, ?_⟩
  filter_upwards [hr, eventually_ge_atTop 1] with n hn hn1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < ε' * n := by positivity
  have hne : ENNReal.ofReal (ε' * n) ≠ 0 := by simpa using hpos
  calc μ n {ω | ε' * n < Z r n ω}
      ≤ μ n {ω | ENNReal.ofReal (ε' * n) ≤ ENNReal.ofReal (Z r n ω)} := by
        apply measure_mono
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Z r n ω) ∂(μ n)) / ENNReal.ofReal (ε' * n) :=
        meas_ge_le_lintegral_div (hmeas r n) hne ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ε' := by
        apply ENNReal.div_le_of_le_mul
        rw [← ENNReal.ofReal_mul hε'.le]
        convert hn using 2
        ring

/-- Proof of Lemma `lem:distance-upper`, "Conclusion ... the claim
follows by letting `ε' → 0`": let `X n` be the number of vertices of
`G_n` at distance `> k_n` from the certified clique, `Y n = |G_n \ G_n^NR|`
and `Z r n` the number of vertices `v` with `∂B_r(v) ≠ ∅` and
`d_NR(v, Giant_n) > k_n`.  Assume:
* on an event `B r n` holding with high probability for every `r`
  ("From ball boundaries to the giant", via Corollary 2.20, imported),
  `X ≤ Y + Z r` (the deterministic case split of the conclusion);
* `Y = o_P(n)` (equation `eqn:giants-coupled`, imported);
* for every `ε' > 0` some `r` has `P[Z r n > ε' n] ≤ ε'` for `n` large
  (the output of `markov_step`).
Then `X = o_P(n)`, which is the statement of Lemma `lem:distance-upper`. -/
theorem distance_upper_conclusion (X Y : ℕ → Ω → ℝ) (Z : ℕ → ℕ → Ω → ℝ)
    (B : ℕ → ℕ → Set Ω)
    (hXle : ∀ r n ω, ω ∈ B r n → X n ω ≤ Y n ω + Z r n ω)
    (hB : ∀ r, WHP μ (B r))
    (hY : ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω | Y n ω ≤ η * n}))
    (hZ : ∀ ε' : ℝ, 0 < ε' → ∃ r, ∀ᶠ n : ℕ in atTop,
      μ n {ω | ε' * n < Z r n ω} ≤ ENNReal.ofReal ε') :
    ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω | X n ω ≤ η * n}) := by
  intro η hη
  apply whp_of_forall_eventually_le
  intro θ hθ
  obtain ⟨t, ht0, htpos, htθ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hθ
  have ht : 0 < t := by simpa using htpos
  set ε' := min (η / 2) (t / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  obtain ⟨r, hr⟩ := hZ ε' hε'0
  have hq : (0 : ℝ≥0∞) < ENNReal.ofReal (t / 4) := by simp; linarith
  have h1 := ENNReal.tendsto_nhds_zero.1 (hB r) _ hq
  have h2 := ENNReal.tendsto_nhds_zero.1 (hY (η / 2) (by linarith)) _ hq
  filter_upwards [hr, h1, h2] with n hrn h1n h2n
  have hsub : {ω | X n ω ≤ η * n}ᶜ ⊆
      ((B r n)ᶜ ∪ {ω | Y n ω ≤ η / 2 * n}ᶜ) ∪ {ω | ε' * n < Z r n ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
      not_lt] at hc hω
    obtain ⟨⟨hb, hy⟩, hz⟩ := hc
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : ε' * n ≤ η / 2 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
    have := hXle r n ω hb
    nlinarith
  have hε't : ENNReal.ofReal ε' ≤ ENNReal.ofReal (t / 2) :=
    ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc μ n {ω | X n ω ≤ η * n}ᶜ
      ≤ μ n (((B r n)ᶜ ∪ {ω | Y n ω ≤ η / 2 * n}ᶜ) ∪ {ω | ε' * n < Z r n ω}) :=
        measure_mono hsub
    _ ≤ μ n (B r n)ᶜ + μ n {ω | Y n ω ≤ η / 2 * n}ᶜ + μ n {ω | ε' * n < Z r n ω} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (t / 4) + ENNReal.ofReal (t / 4) + ENNReal.ofReal (t / 2) := by
        gcongr
        exact hrn.trans hε't
    _ = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
    _ ≤ θ := htθ.le

end DistanceUpper

/-! ## Shell index on an arbitrary graph -/

section Shells

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The shell index `t(u) = d(u, C̄_n)` as a total function: the shell
index `ChungLuShells.shellIdx` of `Harmonic.lean` when the clique is
nonempty, `0` otherwise. -/
noncomputable def tIdx (G : SimpleGraph V) (C : Finset V) (u : V) : ℕ :=
  if hC : C.Nonempty then ChungLuShells.shellIdx G C hC u else 0

set_option linter.unusedSectionVars false in
theorem tIdx_eq (G : SimpleGraph V) {C : Finset V} (hC : C.Nonempty) (u : V) :
    tIdx G C u = ChungLuShells.shellIdx G C hC u := by
  simp [tIdx, hC]

/-- The shell index is at most the distance to any clique vertex. -/
theorem tIdx_le_dist (G : SimpleGraph V) {C : Finset V} {u x : V} (hx : x ∈ C) :
    tIdx G C u ≤ G.dist u x := by
  rw [tIdx_eq G ⟨x, hx⟩]
  exact ChungLuShells.shellIdx_le G C _ u hx

end Shells

/-! ## Corollary `cor:clique-in-giant` -/

section CliqueInGiant

variable {V : Type*}

/-- Proof of Corollary `cor:clique-in-giant`, "these all belong to the
connected component of `C̄_n`; ... it must be `G_n` itself": if some
vertex of the component `c` is connected to a vertex of the clique `C`,
then the whole clique lies in `c`. -/
theorem clique_sub_component (G : SimpleGraph V) {C : Finset V} (hcl : G.IsClique (C : Set V))
    (c : G.ConnectedComponent) {v x : V} (hv : G.connectedComponentMk v = c) (hx : x ∈ C)
    (hvx : G.Reachable v x) : ∀ y ∈ C, G.connectedComponentMk y = c := by
  intro y hy
  rw [← hv, SimpleGraph.ConnectedComponent.eq]
  refine SimpleGraph.Reachable.symm (hvx.trans ?_)
  by_cases hxy : x = y
  · rw [hxy]
  · exact (hcl hx hy hxy).reachable

/-- Proof of Corollary `cor:clique-in-giant`, "the shells partition
`G_n`": once the nonempty clique `C` lies in the component `c`, a
vertex is in `c` if and only if it is connected to `C`, i.e. lies in
some shell `V(k)`. -/
theorem component_iff_reachable_clique (G : SimpleGraph V) {C : Finset V}
    (hCne : C.Nonempty) (c : G.ConnectedComponent)
    (hC : ∀ y ∈ C, G.connectedComponentMk y = c) (u : V) :
    G.connectedComponentMk u = c ↔ ∃ x ∈ C, G.Reachable u x := by
  constructor
  · intro hu
    obtain ⟨x, hx⟩ := hCne
    refine ⟨x, hx, ?_⟩
    rw [← SimpleGraph.ConnectedComponent.eq, hu, hC x hx]
  · rintro ⟨x, hx, hux⟩
    rw [SimpleGraph.ConnectedComponent.sound hux, hC x hx]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}

open scoped Classical in
/-- Corollary `cor:clique-in-giant`.  For each `n`, the random graph
`Gr n ω` lives on a fixed finite vertex set `W n` with the
(deterministic, nonempty) certified clique `C n`, and `giant n ω` is its
largest component.  "Near" vertices are those connected to `C n` within
distance `(1+ε) M n` (with `M n = s_max` in the paper).  Assume:
* `|G_n| = ζ n (1+o_P(1))` (Theorem 4.23 of van der Hofstad, imported);
* the number of vertices of `G_n` that are not near is `o_P(n)` for
  every `ε > 0` (Lemma `lem:distance-upper`);
* the number of vertices of `G_n` with shell index `≤ (1-ε) M n` is
  `o_P(n)` (Corollary `cor:ball-small`).
Then, with high probability, (1) `C̄_n ⊆ G_n`, (2) `G_n` is exactly the
union of the shells (the vertices connected to `C̄_n`), and (3) for every
`ε, η > 0`, at most `η n` vertices of `G_n` lie outside the shells
`V(i)` with `(1-ε) M n < i ≤ (1+ε) M n`. -/
theorem clique_in_giant {ζ : ℝ} (hζ : 0 < ζ) (M : ℕ → ℝ)
    (W : ℕ → Type*) [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (Gr : ∀ n, Ω → SimpleGraph (W n)) (C : ∀ n, Finset (W n))
    (hCne : ∀ n, (C n).Nonempty) (hcl : ∀ n ω, (Gr n ω).IsClique (C n : Set (W n)))
    (giant : ∀ n ω, (Gr n ω).ConnectedComponent)
    (hgiant : ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      |(((univ : Finset (W n)).filter
          (fun u => (Gr n ω).connectedComponentMk u = giant n ω)).card : ℝ) - ζ * n|
        ≤ η * (ζ * n)}))
    (hfar : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      (((univ : Finset (W n)).filter (fun u =>
          (Gr n ω).connectedComponentMk u = giant n ω ∧
          ¬ ∃ x ∈ C n, (Gr n ω).Reachable u x ∧
            ((Gr n ω).dist u x : ℝ) ≤ (1 + ε) * M n)).card : ℝ) ≤ η * n}))
    (hinner : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      (((univ : Finset (W n)).filter (fun u =>
          (Gr n ω).connectedComponentMk u = giant n ω ∧
          (tIdx (Gr n ω) (C n) u : ℝ) ≤ (1 - ε) * M n)).card : ℝ) ≤ η * n})) :
    WHP μ (fun n => {ω | ∀ y ∈ C n, (Gr n ω).connectedComponentMk y = giant n ω}) ∧
    WHP μ (fun n => {ω | ∀ u, (Gr n ω).connectedComponentMk u = giant n ω ↔
        ∃ x ∈ C n, (Gr n ω).Reachable u x}) ∧
    (∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      (((univ : Finset (W n)).filter (fun u =>
          (Gr n ω).connectedComponentMk u = giant n ω ∧
          ¬ ((1 - ε) * M n < tIdx (Gr n ω) (C n) u ∧
              (tIdx (Gr n ω) (C n) u : ℝ) ≤ (1 + ε) * M n))).card : ℝ) ≤ η * n})) := by
  -- (1): the giant has more than `ζn/4` vertices, of which at most `ζn/4` are far.
  have h1 : WHP μ (fun n => {ω | ∀ y ∈ C n, (Gr n ω).connectedComponentMk y = giant n ω}) := by
    have hev := ((hgiant (1 / 2) (by norm_num)).inter (hfar 1 one_pos (ζ / 4) (by linarith)))
    refine hev.mono ?_
    filter_upwards [eventually_ge_atTop 1] with n hn ω hω
    obtain ⟨hg, hf⟩ := hω
    simp only [Set.mem_ofPred_eq] at hg hf
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlt : ((univ : Finset (W n)).filter (fun u =>
          (Gr n ω).connectedComponentMk u = giant n ω ∧
          ¬ ∃ x ∈ C n, (Gr n ω).Reachable u x ∧
            ((Gr n ω).dist u x : ℝ) ≤ (1 + 1) * M n)).card <
        ((univ : Finset (W n)).filter
          (fun u => (Gr n ω).connectedComponentMk u = giant n ω)).card := by
      have h1 := (abs_le.1 hg).1
      have h2 : (0 : ℝ) < ζ * n := by positivity
      rw [← Nat.cast_lt (α := ℝ)]
      by_contra hcon
      rw [not_lt] at hcon
      have h3 := hcon.trans (le_of_eq_of_le (by congr! 3) hf)
      linarith
    obtain ⟨v, hv, hvn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hv hvn
    obtain ⟨x, hx, hvx, -⟩ := hvn hv
    exact clique_sub_component (Gr n ω) (hcl n ω) (giant n ω) hv hx hvx
  refine ⟨h1, ?_, ?_⟩
  · refine h1.mono (Eventually.of_forall fun n ω hω => ?_)
    exact fun u => component_iff_reachable_clique (Gr n ω) (hCne n) (giant n ω) hω u
  · intro ε hε η hη
    refine ((hinner ε hε (η / 2) (by linarith)).inter
      (hfar ε hε (η / 2) (by linarith))).mono (Eventually.of_forall fun n ω hω => ?_)
    obtain ⟨hi, hf⟩ := hω
    simp only [Set.mem_ofPred_eq] at hi hf ⊢
    refine le_trans ?_ (add_le_add hi hf |>.trans_eq (by ring))
    rw [← Nat.cast_add]
    norm_cast
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_and_or,
      not_lt, not_le] at hu ⊢
    obtain ⟨hug, hu | hu⟩ := hu
    · exact Or.inl ⟨hug, hu⟩
    · refine Or.inr ⟨hug, ?_⟩
      rintro ⟨x, hx, -, hdx⟩
      have : (tIdx (Gr n ω) (C n) u : ℝ) ≤ (Gr n ω).dist u x := by
        exact_mod_cast tIdx_le_dist (Gr n ω) hx
      linarith

end CliqueInGiant

/-! ## Theorem `thm:harmonic-centrality-expected` -/

section HarmonicExpected

/-- Proof of Theorem `thm:harmonic-centrality-expected`, the inner
vertices: `n e^(-c (log n)^ξ) = o(n / s_max)`, i.e.
`e^(-c (log n)^ξ) · s_max → 0` (for `c, ξ > 0`, `2 < γ < 3`; the paper
uses `c = δ/8`, `ξ = ε'`). -/
theorem inner_littleO {γ c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    Tendsto (fun n : ℕ => Real.exp (-(c * Real.log n ^ ξ)) * sMax γ n) atTop (𝓝 0) := by
  -- `y e^(-c y) → 0`
  have hy : Tendsto (fun y : ℝ => y * Real.exp (-(c * y))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    have h' := h.const_mul c⁻¹
    rw [mul_zero] at h'
    refine h'.congr fun y => ?_
    simp only [Function.comp, pow_one, id]
    field_simp
  -- `e^(-c L^ξ) log L → 0` as `L → ∞`
  have hL : Tendsto (fun L : ℝ => Real.exp (-(c * L ^ ξ)) * Real.log L) atTop (𝓝 0) := by
    have hup := (hy.comp (tendsto_rpow_atTop hξ)).const_mul ξ⁻¹
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with L hL
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hL)
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have hlog : Real.log L ≤ ξ⁻¹ * L ^ ξ := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL ξ)
        rw [Real.log_rpow hL] at h1
        rw [le_inv_mul_iff₀ hξ]
        linarith
      simp only [Function.comp]
      calc Real.exp (-(c * L ^ ξ)) * Real.log L
          ≤ Real.exp (-(c * L ^ ξ)) * (ξ⁻¹ * L ^ ξ) :=
            mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
        _ = ξ⁻¹ * (L ^ ξ * Real.exp (-(c * L ^ ξ))) := by ring
  have h := (hL.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).div_const
    |Real.log (γ - 2)|
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp, sMax]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proof of Theorem `thm:harmonic-centrality-expected`, the three-class
split for a fixed graph (the giant component, connected, with the
certified clique `C`), deterministic.  For `v` in shell `V(s)` and
`M = s_max > 0`, `0 < ε' < 1/2`, `s + 1 ≤ ε' M` ("`s` fixed, `n`
large"), with `I` the number of inner vertices (`t(u) ≤ (1-ε')M`) and
`F` the number of far vertices (`t(u) > (1+ε')M`):
`(|V| - 1 - I - F) / ((1+2ε')M) ≤ harm(v) ≤ I + F/M + |V|/((1-2ε')M)`.
The inner summands are at most `1`, the far ones at most `1/s_max`
(by `eqn:shell-lipschitz`), the bulk ones are sandwiched by
`eqn:shell-lipschitz` and the hierarchical path. -/
theorem harm_three_class (G : SimpleGraph V) (C : Finset V) (hconn : G.Connected)
    (hclique : G.IsClique (C : Set V)) (hC : C.Nonempty) (v : V) {s : ℕ}
    (hv : tIdx G C v = s) {M ε' : ℝ} (hM : 0 < M) (hε'0 : 0 < ε') (hε' : ε' < 1 / 2)
    (hs : (s : ℝ) + 1 ≤ ε' * M) :
    ((Fintype.card V : ℝ) - 1
        - ((univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε') * M).card : ℝ)
        - ((univ.filter fun u => (1 + ε') * M < tIdx G C u).card : ℝ))
        / ((1 + 2 * ε') * M) ≤ ChungLuShells.harm G v ∧
    ChungLuShells.harm G v ≤
      ((univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε') * M).card : ℝ)
        + ((univ.filter fun u => (1 + ε') * M < tIdx G C u).card : ℝ) / M
        + (Fintype.card V : ℝ) / ((1 - 2 * ε') * M) := by
  set t : V → ℝ := fun u => (tIdx G C u : ℝ) with ht
  set U := (univ : Finset V).erase v with hU
  set f : V → ℝ := fun u => 1 / (G.dist v u : ℝ) with hf
  set pI : V → Prop := fun u => t u ≤ (1 - ε') * M
  set pF : V → Prop := fun u => (1 + ε') * M < t u
  set UI := U.filter pI
  set UF := (U.filter (fun u => ¬ pI u)).filter pF
  set UB := (U.filter (fun u => ¬ pI u)).filter (fun u => ¬ pF u)
  have hharm : ChungLuShells.harm G v = ∑ u ∈ UI, f u + ∑ u ∈ UF, f u + ∑ u ∈ UB, f u := by
    rw [add_assoc, Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]
    rfl
  -- distance facts
  have hts : ∀ u, t u - s ≤ G.dist v u := by
    intro u
    have h := ChungLuShells.shellIdx_le_dist_add G C hconn hC u v
    rw [← tIdx_eq G hC, ← tIdx_eq G hC, hv, SimpleGraph.dist_comm] at h
    simp only [ht]
    have : (tIdx G C u : ℝ) ≤ (G.dist v u : ℝ) + s := by exact_mod_cast h
    linarith
  have hhier : ∀ u, (G.dist v u : ℝ) ≤ t u + s + 1 := by
    intro u
    have h := ChungLuShells.dist_le_hierarchical G C hconn hclique hC v u
    rw [← tIdx_eq G hC, ← tIdx_eq G hC, hv] at h
    simp only [ht]
    have : (G.dist v u : ℝ) ≤ s + tIdx G C u + 1 := by exact_mod_cast h
    linarith
  have hd1 : ∀ u ∈ U, (1 : ℝ) ≤ G.dist v u := by
    intro u hu
    have := hconn.pos_dist_of_ne (Ne.symm (Finset.ne_of_mem_erase hu))
    exact_mod_cast this
  have hsM : (s : ℝ) ≤ ε' * M := by linarith
  -- the three bounds
  have hIsum : ∑ u ∈ UI, f u ≤ UI.card := by
    have := ChungLuShells.sum_inv_le_card_div UI (fun u => (G.dist v u : ℝ)) one_pos
      (fun u hu => hd1 u (Finset.mem_of_mem_filter u hu))
    rwa [div_one] at this
  have hFsum : ∑ u ∈ UF, f u ≤ UF.card / M :=
    ChungLuShells.sum_inv_le_card_div UF (fun u => (G.dist v u : ℝ)) hM fun u hu => by
      have hF : pF u := (Finset.mem_filter.1 hu).2
      exact (ChungLuShells.harm_far_dist hsM hF (hts u)).le
  have hbulk : ∀ u ∈ UB, (1 - 2 * ε') * M ≤ G.dist v u ∧ (G.dist v u : ℝ) ≤ (1 + 2 * ε') * M := by
    intro u hu
    have h1 := Finset.mem_filter.1 hu
    have h2 := Finset.mem_filter.1 h1.1
    have hI : ¬ pI u := h2.2
    have hF : ¬ pF u := h1.2
    simp only [pI, pF, not_le, not_lt] at hI hF
    exact ChungLuShells.harm_bulk_sandwich hs hI hF (hts u) (hhier u)
  have hpos1 : 0 < (1 - 2 * ε') * M := by nlinarith
  have hpos2 : 0 < (1 + 2 * ε') * M := by nlinarith
  obtain ⟨hBlo, hBup⟩ := ChungLuShells.harm_bulk_contribution UB (fun u => (G.dist v u : ℝ))
    hpos1 (fun u hu => (hbulk u hu).1) (fun u hu => (hbulk u hu).2)
  -- cardinalities
  have hcardU : (U.card : ℝ) = Fintype.card V - 1 := by
    rw [hU, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨v⟩)]
    simp
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := U) pI
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := U.filter (fun u => ¬ pI u)) pF
  have hUI : UI.card ≤ (univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε') * M).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hUF : UF.card ≤ (univ.filter fun u => (1 + ε') * M < tIdx G C u).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hUB : (UB.card : ℝ) ≤ Fintype.card V := by
    have : UB.card ≤ Fintype.card V :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
    exact_mod_cast this
  have hUIr : (UI.card : ℝ) ≤
      ((univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε') * M).card : ℝ) := by
    exact_mod_cast hUI
  have hUFr : (UF.card : ℝ) ≤
      ((univ.filter fun u => (1 + ε') * M < tIdx G C u).card : ℝ) := by
    exact_mod_cast hUF
  have hBcard : (Fintype.card V : ℝ) - 1
      - ((univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε') * M).card : ℝ)
      - ((univ.filter fun u => (1 + ε') * M < tIdx G C u).card : ℝ) ≤ UB.card := by
    have e1 : (UI.card : ℝ) + ((U.filter (fun u => ¬ pI u)).card : ℝ) = U.card := by
      exact_mod_cast hsplit1
    have e2 : (UF.card : ℝ) + (UB.card : ℝ) = (U.filter (fun u => ¬ pI u)).card := by
      exact_mod_cast hsplit2
    linarith
  have hnn : ∀ S : Finset V, 0 ≤ ∑ u ∈ S, f u := fun S =>
    Finset.sum_nonneg fun u _ => by simp only [hf]; positivity
  constructor
  · rw [hharm]
    calc _ ≤ (UB.card : ℝ) / ((1 + 2 * ε') * M) :=
          div_le_div_of_nonneg_right hBcard hpos2.le
      _ ≤ ∑ u ∈ UB, f u := hBlo
      _ ≤ _ := by linarith [hnn UI, hnn UF]
  · rw [hharm]
    have h1 : (UF.card : ℝ) / M ≤
        ((univ.filter fun u => (1 + ε') * M < tIdx G C u).card : ℝ) / M :=
      div_le_div_of_nonneg_right hUFr hM.le
    have h2 : (UB.card : ℝ) / ((1 - 2 * ε') * M) ≤ (Fintype.card V : ℝ) / ((1 - 2 * ε') * M) :=
      div_le_div_of_nonneg_right hUB hpos1.le
    linarith

/-- Proof of Theorem `thm:harmonic-centrality-expected`, "Summing the
three contributions ... Choosing `ε'`": the deterministic-asymptotic
combination for one graph.  With `K = ζ n / M`, `0 < ε ≤ 1`,
`ε' = ε/8`, `M ≥ 1`, `s + 1 ≤ ε' M`, and the counts
`I ≤ (ε/32) K` (inner), `F ≤ (ε/32) ζ n` (far),
`|N - ζ n| ≤ (ε/32) ζ n` (giant size `N`), `1 ≤ (ε/32) ζ n`, every
vertex `v ∈ V(s)` satisfies `(1-ε) K ≤ harm(v) ≤ (1+ε) K`. -/
theorem harm_combination (G : SimpleGraph V) (C : Finset V) (hconn : G.Connected)
    (hclique : G.IsClique (C : Set V)) (hC : C.Nonempty) (v : V) {s : ℕ}
    (hv : tIdx G C v = s) {M ε Z : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hZ : 0 < Z) (hs : (s : ℝ) + 1 ≤ ε / 8 * M)
    (hI : ((univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε / 8) * M).card : ℝ)
      ≤ ε / 32 * (Z / M))
    (hF : ((univ.filter fun u => (1 + ε / 8) * M < tIdx G C u).card : ℝ) ≤ ε / 32 * Z)
    (hN : |(Fintype.card V : ℝ) - Z| ≤ ε / 32 * Z) (h1 : 1 ≤ ε / 32 * Z) :
    (1 - ε) * (Z / M) ≤ ChungLuShells.harm G v ∧
      ChungLuShells.harm G v ≤ (1 + ε) * (Z / M) := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hlo, hup⟩ := harm_three_class G C hconn hclique hC v hv hM0 (by positivity)
    (by linarith) hs
  set I := ((univ.filter fun u => (tIdx G C u : ℝ) ≤ (1 - ε / 8) * M).card : ℝ)
  set F := ((univ.filter fun u => (1 + ε / 8) * M < tIdx G C u).card : ℝ)
  set N := (Fintype.card V : ℝ)
  set K := Z / M with hK
  have hN' := abs_le.1 hN
  have hKZ : K ≤ Z := div_le_self hZ.le hM
  have hKpos : 0 < K := div_pos hZ hM0
  have hp : 0 < 1 + 2 * (ε / 8) := by linarith
  have hm : 0 < 1 - 2 * (ε / 8) := by linarith
  refine ChungLuShells.harm_final_combination (a := -(ε / 8)) (b := 0) (c := ε / 32)
    (e := ε / 16) (η := ε / 8) (ε' := ε / 8) hKpos hε0 hε1 (by positivity) le_rfl
    (by positivity) le_rfl le_rfl (by positivity) (by linarith) (by linarith) ?_ ?_
  · refine le_trans ?_ hlo
    have heq : K * ((1 + -(ε / 8)) / (1 + 2 * (ε / 8)) - 0)
        = ((1 - ε / 8) * Z) / ((1 + 2 * (ε / 8)) * M) := by
      rw [hK]; field_simp; ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : I ≤ ε / 32 * Z := hI.trans (mul_le_mul_of_nonneg_left hKZ (by positivity))
    linarith
  · refine hup.trans ?_
    have heq : K * ((1 + ε / 32) / (1 - 2 * (ε / 8)) + ε / 16)
        = ε / 32 * K + (ε / 32 * Z) / M + ((1 + ε / 32) * Z) / ((1 - 2 * (ε / 8)) * M) := by
      rw [hK]; field_simp; ring
    rw [heq]
    have h2 : F / M ≤ (ε / 32 * Z) / M := div_le_div_of_nonneg_right hF hM0.le
    have h3 : N / ((1 - 2 * (ε / 8)) * M) ≤ ((1 + ε / 32) * Z) / ((1 - 2 * (ε / 8)) * M) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}

/-- Theorem `thm:harmonic-centrality-expected`, first formulation: for
`2 < γ < 3`, fixed `s` and `ε > 0`, with high probability every vertex
`v ∈ V(s)` satisfies
`(1-ε) ζ n / s_max ≤ harm(v) ≤ (1+ε) ζ n / s_max`, where
`s_max = log log n / |log(γ-2)|`.

Model: `G n ω` is the giant component `G_n` as a connected graph on the
vertex type `V n ω`, with the certified clique `C n ω` (contained in
`G_n` by Corollary `cor:clique-in-giant`); `harm` computed in `G_n`
equals `harm` in the whole graph, the other vertices being unreachable
(proved in `HarmGiant.lean`, where `harmonic_centrality_expected_whole`
restates this theorem for the whole graph).
Hypotheses (all with high probability): `C̄_n` is a nonempty clique;
`|G_n| = ζ n (1+o_P(1))` (Theorem 4.23 of van der Hofstad, imported);
for every `ξ ∈ (0,1)`, at most `n e^(-c(log n)^ξ)` vertices have shell
index `≤ (1-ξ) s_max` (Corollary `cor:ball-small`, with `c = δ/8`);
for every `ξ > 0`, the vertices of shell index `> (1+ξ) s_max` are
`o_P(n)` (Lemma `lem:distance-upper`).  The conclusion holds
simultaneously for all `v ∈ V(s)`. -/
theorem harmonic_centrality_expected {γ ζ c : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (hζ : 0 < ζ)
    (hc : 0 < c)
    (V : ℕ → Ω → Type*) [∀ n ω, Fintype (V n ω)] [∀ n ω, DecidableEq (V n ω)]
    (G : ∀ n ω, SimpleGraph (V n ω)) (C : ∀ n ω, Finset (V n ω))
    (hconn : ∀ n ω, (G n ω).Connected)
    (hclique : WHP μ (fun n => {ω | (C n ω).Nonempty ∧ (G n ω).IsClique (C n ω : Set (V n ω))}))
    (hgiant : ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      |(Fintype.card (V n ω) : ℝ) - ζ * n| ≤ η * (ζ * n)}))
    (hinner : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → WHP μ (fun n => {ω |
      (((univ : Finset (V n ω)).filter
          (fun u => (tIdx (G n ω) (C n ω) u : ℝ) ≤ (1 - ξ) * sMax γ n)).card : ℝ)
        ≤ n * Real.exp (-(c * Real.log n ^ ξ))}))
    (hfar : ∀ ξ : ℝ, 0 < ξ → ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      (((univ : Finset (V n ω)).filter
          (fun u => (1 + ξ) * sMax γ n < tIdx (G n ω) (C n ω) u)).card : ℝ) ≤ η * n}))
    (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    WHP μ (fun n => {ω | ∀ v : V n ω, tIdx (G n ω) (C n ω) v = s →
      (1 - ε) * (ζ * n / sMax γ n) ≤ ChungLuShells.harm (G n ω) v ∧
      ChungLuShells.harm (G n ω) v ≤ (1 + ε) * (ζ * n / sMax γ n)}) := by
  set ε1 := min ε 1 with hε1
  have hε10 : 0 < ε1 := lt_min hε one_pos
  have hε11 : ε1 ≤ 1 := min_le_right _ _
  have hε1ε : ε1 ≤ ε := min_le_left _ _
  have hM := sMax_tendsto_atTop h2 h3
  -- deterministic eventualities
  have hin := inner_littleO (γ := γ) hc (show 0 < ε1 / 8 by positivity)
  have hev1 : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(c * Real.log n ^ (ε1 / 8))) * sMax γ n ≤ ε1 / 32 * ζ :=
    hin.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ n : ℕ in atTop, (s : ℝ) + 1 ≤ ε1 / 8 * sMax γ n := by
    filter_upwards [hM.eventually_ge_atTop (((s : ℝ) + 1) / (ε1 / 8))] with n hn
    rwa [div_le_iff₀ (by positivity), mul_comm] at hn
  have hev3 : ∀ᶠ n : ℕ in atTop, 1 ≤ ε1 / 32 * (ζ * n) := by
    have : Tendsto (fun n : ℕ => ε1 / 32 * (ζ * n)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hζ).const_mul_atTop (by positivity)
    exact this.eventually_ge_atTop 1
  have hev4 := hM.eventually_ge_atTop 1
  refine ((((hclique.inter (hinner (ε1 / 8) (by positivity) (by linarith))).inter
    (hfar (ε1 / 8) (by positivity) (ε1 / 32 * ζ) (by positivity))).inter
    (hgiant (ε1 / 32) (by positivity)))).mono ?_
  filter_upwards [hev1, hev2, hev3, hev4] with n h1 h2' h3' h4 ω hω v hv
  obtain ⟨⟨⟨⟨hCne, hcl⟩, hI⟩, hF⟩, hN⟩ := hω
  simp only [Set.mem_ofPred_eq] at hI hF hN
  have hM0 : 0 < sMax γ n := by linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [this] at h3'; linarith
  have hI' : ((univ.filter fun u => (tIdx (G n ω) (C n ω) u : ℝ)
      ≤ (1 - ε1 / 8) * sMax γ n).card : ℝ) ≤ ε1 / 32 * (ζ * n / sMax γ n) := by
    refine hI.trans ?_
    rw [mul_div_assoc', le_div_iff₀ hM0]
    calc n * Real.exp (-(c * Real.log n ^ (ε1 / 8))) * sMax γ n
        = n * (Real.exp (-(c * Real.log n ^ (ε1 / 8))) * sMax γ n) := by ring
      _ ≤ n * (ε1 / 32 * ζ) := mul_le_mul_of_nonneg_left h1 hn0.le
      _ = ε1 / 32 * (ζ * n) := by ring
  have hF' : ((univ.filter fun u => (1 + ε1 / 8) * sMax γ n
      < tIdx (G n ω) (C n ω) u).card : ℝ) ≤ ε1 / 32 * (ζ * n) := by
    refine hF.trans (le_of_eq ?_); ring
  obtain ⟨hlo, hup⟩ := harm_combination (G n ω) (C n ω) (hconn n ω) hcl hCne v hv h4 hε10
    hε11 (by positivity) h2' hI' hF' hN h3'
  have hK : 0 ≤ ζ * n / sMax γ n := by positivity
  constructor
  · calc (1 - ε) * (ζ * n / sMax γ n) ≤ (1 - ε1) * (ζ * n / sMax γ n) :=
          mul_le_mul_of_nonneg_right (by linarith) hK
      _ ≤ _ := hlo
  · calc ChungLuShells.harm (G n ω) v ≤ (1 + ε1) * (ζ * n / sMax γ n) := hup
      _ ≤ (1 + ε) * (ζ * n / sMax γ n) := mul_le_mul_of_nonneg_right (by linarith) hK

/-- Theorem `thm:harmonic-centrality-expected`, second formulation
("the second formulation follows since `n_g = ζ n (1+o_P(1))`"): under
the same hypotheses, for every `ε > 0`, with high probability every
`v ∈ V(s)` satisfies `|harm(v) - n_g/s_max| ≤ ε n_g/s_max`, where
`n_g = |G_n|`; that is, `harm(v) = (1+o(1)) |log(γ-2)| n_g / log log n`
uniformly over `v ∈ V(s)`. -/
theorem harmonic_centrality_expected_ng {γ ζ c : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (hζ : 0 < ζ)
    (hc : 0 < c)
    (V : ℕ → Ω → Type*) [∀ n ω, Fintype (V n ω)] [∀ n ω, DecidableEq (V n ω)]
    (G : ∀ n ω, SimpleGraph (V n ω)) (C : ∀ n ω, Finset (V n ω))
    (hconn : ∀ n ω, (G n ω).Connected)
    (hclique : WHP μ (fun n => {ω | (C n ω).Nonempty ∧ (G n ω).IsClique (C n ω : Set (V n ω))}))
    (hgiant : ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      |(Fintype.card (V n ω) : ℝ) - ζ * n| ≤ η * (ζ * n)}))
    (hinner : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → WHP μ (fun n => {ω |
      (((univ : Finset (V n ω)).filter
          (fun u => (tIdx (G n ω) (C n ω) u : ℝ) ≤ (1 - ξ) * sMax γ n)).card : ℝ)
        ≤ n * Real.exp (-(c * Real.log n ^ ξ))}))
    (hfar : ∀ ξ : ℝ, 0 < ξ → ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      (((univ : Finset (V n ω)).filter
          (fun u => (1 + ξ) * sMax γ n < tIdx (G n ω) (C n ω) u)).card : ℝ) ≤ η * n}))
    (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    WHP μ (fun n => {ω | ∀ v : V n ω, tIdx (G n ω) (C n ω) v = s →
      |ChungLuShells.harm (G n ω) v - Fintype.card (V n ω) / sMax γ n|
        ≤ ε * (Fintype.card (V n ω) / sMax γ n)}) := by
  set ε1 := min ε 1 with hε1
  have hε10 : 0 < ε1 := lt_min hε one_pos
  have hε11 : ε1 ≤ 1 := min_le_right _ _
  have hε1ε : ε1 ≤ ε := min_le_left _ _
  have hmain := harmonic_centrality_expected h2 h3 hζ hc V G C hconn hclique hgiant hinner hfar
    s (show 0 < ε1 / 4 by positivity)
  refine (hmain.inter (hgiant (ε1 / 4) (by positivity))).mono ?_
  filter_upwards [(sMax_tendsto_atTop h2 h3).eventually_gt_atTop 0] with n hM0 ω hω v hv
  obtain ⟨hH, hN⟩ := hω
  simp only [Set.mem_ofPred_eq] at hH hN
  obtain ⟨hlo, hup⟩ := hH v hv
  set M := sMax γ n
  set K := ζ * n / M with hK
  set A := (Fintype.card (V n ω) : ℝ) / M with hA
  have hK0 : 0 ≤ K := by positivity
  -- `|A - K| ≤ (ε1/4) K`
  have hAK : |A - K| ≤ ε1 / 4 * K := by
    rw [hA, hK, ← sub_div, abs_div, abs_of_pos hM0, mul_div_assoc']
    exact div_le_div_of_nonneg_right hN hM0.le
  obtain ⟨hAK1, hAK2⟩ := abs_le.1 hAK
  rw [abs_le]
  have hεA : ε1 * A ≤ ε * A := mul_le_mul_of_nonneg_right hε1ε (by positivity)
  have hprod : ε1 * ((1 - ε1 / 4) * K) ≤ ε1 * A :=
    mul_le_mul_of_nonneg_left (by linarith) hε10.le
  have hk : ε1 * K * (1 / 2) ≤ ε1 * ((1 - ε1 / 4) * K) := by
    have : (1 / 2 : ℝ) ≤ 1 - ε1 / 4 := by linarith
    nlinarith [mul_nonneg hε10.le hK0]
  constructor <;> nlinarith [mul_nonneg hε10.le hK0]

end HarmonicExpected

/-! ## Lemma `lemma:explore`: the deterministic core -/

section Explore

variable {V : Type*}

/-- The exploration layers of Lemma `lemma:explore`: `layers G X r` is
the pair `(L_r, B_r)` with `L_0 = B_0 = X`,
`L_{r+1} = {u ∉ B_r : u adjacent to some vertex of L_r}` and
`B_{r+1} = B_r ∪ L_{r+1}`. -/
def layers (G : SimpleGraph V) (X : Set V) : ℕ → Set V × Set V
  | 0 => (X, X)
  | r + 1 =>
    ((layers G X r).2ᶜ ∩ {u | ∃ x ∈ (layers G X r).1, G.Adj u x},
      (layers G X r).2 ∪ ((layers G X r).2ᶜ ∩ {u | ∃ x ∈ (layers G X r).1, G.Adj u x}))

theorem layer_subset_ball (G : SimpleGraph V) (X : Set V) (r : ℕ) :
    (layers G X r).1 ⊆ (layers G X r).2 := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact Set.subset_union_right

theorem ball_mono (G : SimpleGraph V) (X : Set V) {k r : ℕ} (h : k ≤ r) :
    (layers G X k).2 ⊆ (layers G X r).2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- Proof of Lemma `lemma:explore`, "The layers `L_0, ..., L_r` are
determined by the edges with an endpoint in `B_{r-1}`" (stated with
`r+1` for `r`): if two graphs have the same edges at every vertex of the
ball `B_r` of the first one, they have the same layers and balls up to
index `r+1`. -/
theorem layers_eq_of_agree (G G' : SimpleGraph V) (X : Set V) (r : ℕ)
    (hag : ∀ a ∈ (layers G X r).2, ∀ b, G.Adj a b ↔ G'.Adj a b) :
    ∀ k ≤ r + 1, layers G X k = layers G' X k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkr : k ≤ r := by omega
    have IH := ih (by omega)
    have hadj : {u | ∃ x ∈ (layers G X k).1, G.Adj u x}
        = {u | ∃ x ∈ (layers G' X k).1, G'.Adj u x} := by
      rw [← IH]
      ext u
      simp only [Set.mem_ofPred_eq]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have hxB : x ∈ (layers G X r).2 := ball_mono G X hkr (layer_subset_ball G X k hx)
      rw [G.adj_comm, G'.adj_comm]
      exact hag x hxB u
    simp only [layers]
    rw [hadj, IH]

/-- Proof of Lemma `lemma:explore`, "The edges between a vertex
`u ∉ B_r` and `L_r` have no endpoint in `B_{r-1}`" (stated with `r+1`
for `r`): for `u ∉ B_{r+1}` and `x ∈ L_{r+1}`, neither `u` nor `x` lies
in `B_r`, so by `layers_eq_of_agree` these pairs are not among those
determining `L_0, ..., L_{r+1}`. -/
theorem explore_fresh_pairs (G : SimpleGraph V) (X : Set V) (r : ℕ) {u x : V}
    (hu : u ∉ (layers G X (r + 1)).2) (hx : x ∈ (layers G X (r + 1)).1) :
    u ∉ (layers G X r).2 ∧ x ∉ (layers G X r).2 :=
  ⟨fun h => hu (Set.subset_union_left h), hx.1⟩

end Explore

end AsymHarmonic

end ChungLuShells
