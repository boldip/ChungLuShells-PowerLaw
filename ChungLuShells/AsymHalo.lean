/-
  Asymptotic steps of the halo lemmas and theorems:
  Lemma `lemma:whalo` (conclusion), Lemma `lemma:whaloweight` (limits),
  Remark `rem:whaloweight-hyp`, Theorem `thm:maincliquehalo`,
  Corollary `cor:certified-halo-weight`, and the asymptotic combination
  (expectations and laws of large numbers) of the proofs of Theorems
  `thm:central-halo-size` and `thm:central-halo-weight`.

  The deterministic two-sided bounds (`HaloAssembly.whalo`,
  `HaloAssembly.uniform`) are already formalized; here they are turned
  into `~` statements along `n → ∞`. Model-specific probabilistic inputs
  (expectation identities, variance bounds, the greedy independence
  bound `eq:greedy-independence`, the clique-size and clique-weight
  estimates) enter as explicit hypotheses on abstract random variables
  on a probability space; Chebyshev and Markov steps are proved here
  from mathlib.
-/
import Mathlib
import ChungLuShells.HaloAssembly
import ChungLuShells.CentralHalo
import ChungLuShells.CentralSteps

open Real Filter Topology Asymptotics Finset

namespace ChungLuShells

namespace AsymHalo

open HaloAssembly

/-! ### Generic real-sequence helpers -/

/-- If `|u n - v n| ≤ r n * v n` eventually, with `v ≥ 0` and `r → 0`,
then `u ~ v`. -/
theorem isEquivalent_of_rel {u v r : ℕ → ℝ} (hv : ∀ᶠ n in atTop, 0 ≤ v n)
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |u n - v n| ≤ r n * v n) :
    u ~[atTop] v := by
  refine IsLittleO.isEquivalent (isLittleO_iff.2 fun c hc => ?_)
  filter_upwards [hv, h, hr.eventually (ge_mem_nhds hc)] with n hvn hn hrn
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hvn]
  exact le_trans hn (mul_le_mul_of_nonneg_right hrn hvn)

/-- If for every `ε > 0` eventually `|u n - v n| ≤ ε * v n`, with `v ≥ 0`,
then `u ~ v`. -/
theorem isEquivalent_of_eps {u v : ℕ → ℝ} (hv : ∀ᶠ n in atTop, 0 ≤ v n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, |u n - v n| ≤ ε * v n) : u ~[atTop] v := by
  refine IsLittleO.isEquivalent (isLittleO_iff.2 fun c hc => ?_)
  filter_upwards [hv, h c hc] with n hvn hn
  simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hvn] using hn

/-- `n^(-b) → 0` for `b > 0` (along the naturals). -/
theorem tendsto_npow_neg {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-b)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop

/-- `n^b → ∞` for `b > 0` (along the naturals). -/
theorem tendsto_npow_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ b) atTop atTop :=
  (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop

/-- `n^p = O(n^q)` for `p ≤ q`. -/
theorem npow_isBigO {p q : ℝ} (h : p ≤ q) :
    (fun n : ℕ => (n : ℝ) ^ p) =O[atTop] (fun n : ℕ => (n : ℝ) ^ q) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn' h

/-- `n^p = o(n^q)` for `p < q`. -/
theorem npow_isLittleO {p q : ℝ} (h : p < q) :
    (fun n : ℕ => (n : ℝ) ^ p) =o[atTop] (fun n : ℕ => (n : ℝ) ^ q) := by
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (by positivity)
  · refine (tendsto_npow_neg (b := q - p) (by linarith)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_sub hn', neg_sub]

/-- Square roots of `O(n^c)` quantities are `O(n^(c/2))`. -/
theorem sqrt_isBigO {f : ℕ → ℝ} {c : ℝ} (hf : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ c)) :
    (fun n => √(f n)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (c / 2)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.1 hf
  refine IsBigO.of_bound (√(max C 0)) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0 c), Real.norm_eq_abs] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity)]
  have h1 : f n ≤ max C 0 * (n : ℝ) ^ c :=
    le_trans (le_abs_self _) (le_trans hn
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  calc √(f n) ≤ √(max C 0 * (n : ℝ) ^ c) := Real.sqrt_le_sqrt h1
    _ = √(max C 0) * (n : ℝ) ^ (c / 2) := by
      rw [Real.sqrt_mul (le_max_right _ _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn0]
      ring_nf

/-- Product of polynomial bounds. -/
theorem npow_mul_isBigO {f g : ℕ → ℝ} {p q : ℝ}
    (hf : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ p)) (hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ q)) :
    (fun n => f n * g n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (p + q)) := by
  refine (hf.mul hg).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_mul, Real.rpow_add hn']

/-! ### Model facts: `S`, `w_max` -/

section model

variable {γ : ℝ}

/-- `S ≤ (γ-1)/(γ-2) n` (from `eqn:S-sharp`). -/
theorem S_le (h2 : 2 < γ) {n : ℕ} (hn : 1 ≤ n) : Ssum γ n ≤ (γ - 1) / (γ - 2) * n := by
  obtain ⟨-, hsh⟩ := CliqueSteps.S_sharp h2 n hn
  rw [← Ssum_eq] at hsh
  have : 0 ≤ (n : ℝ) ^ (1 / (γ - 1)) / (γ - 2) := by
    have : 0 < γ - 2 := by linarith
    positivity
  linarith

/-- `S ∼ (γ-1)/(γ-2) n` (`eqn:S`, from `eqn:S-sharp`). -/
theorem S_equiv (h2 : 2 < γ) :
    (fun n => Ssum γ n) ~[atTop] (fun n : ℕ => (γ - 1) / (γ - 2) * n) := by
  have hK : 0 < (γ - 1) / (γ - 2) := div_pos (by linarith) (by linarith)
  have hb : 0 < (γ - 2) / (γ - 1) := div_pos (by linarith) (by linarith)
  refine isEquivalent_of_rel (r := fun n : ℕ => (n : ℝ) ^ (-((γ - 2) / (γ - 1))))
    (Eventually.of_forall fun n => by positivity) (tendsto_npow_neg hb) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hsl, hsh⟩ := CliqueSteps.S_sharp h2 n hn
  rw [← Ssum_eq] at hsl hsh
  have hw : (n : ℝ) ^ (1 / (γ - 1)) = (n : ℝ) ^ (-((γ - 2) / (γ - 1))) * n := by
    rw [← HaloSteps.wmax_div_n (by linarith) hn0]; field_simp
  have hw0 : 0 ≤ (n : ℝ) ^ (1 / (γ - 1)) := by positivity
  have : 0 < γ - 2 := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_comm ((γ - 1) / (γ - 2)) ((n : ℝ) ^ (1 / (γ - 1)))]
  · have : 0 ≤ (n : ℝ) ^ (1 / (γ - 1)) / (γ - 2) := by positivity
    nlinarith

/-- `S → ∞` (since `S ≥ n`), used with Lemma `lemma:W`. -/
theorem S_tendsto_atTop (h2 : 2 < γ) : Tendsto (fun n => Ssum γ n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  exact Eventually.of_forall fun n => n_le_S (by linarith)

/-- `S > 0` eventually (`S ≥ n`, see the setup of Lemma `lemma:whalo`). -/
theorem S_pos' (h2 : 2 < γ) : ∀ᶠ n in atTop, 0 < Ssum γ n := by
  filter_upwards [eventually_ge_atTop 1] with n hn using S_pos (by linarith) hn

/-- Conclusion of the proof of Lemma `lemma:whalo`:
`w_max/S ≤ w_max/n = n^(-(γ-2)/(γ-1)) → 0`. -/
theorem wmax_div_S_tendsto (h2 : 2 < γ) :
    Tendsto (fun n => wmax γ n / Ssum γ n) atTop (𝓝 0) := by
  have hb : 0 < (γ - 2) / (γ - 1) := div_pos (by linarith) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_npow_neg hb)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := S_pos (γ := γ) (by linarith) hn
    unfold wmax; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← HaloSteps.wmax_div_n (by linarith) hn0]
    exact HaloSteps.wmax_div_S_le (by unfold wmax; positivity) hn0 (n_le_S (by linarith))

end model

/-! ### Lemma `lemma:whalo` and Lemma `lemma:whaloweight`: the limits -/

section halo

variable {γ : ℝ}

/-- **Lemma `lemma:whalo`, final claim** ("If `W/S → 0` ... hence
`E|∂X|/W → 1`"): for every sequence of nonempty sets `X_n` of vertices
with `W(X_n)/S → 0`, `φ(X_n) = E|∂X_n| ∼ W(X_n)`. -/
theorem whalo_equiv (h2 : 2 < γ) (h3 : γ < 3) (X : ∀ n : ℕ, Finset (Fin n))
    (hX : ∀ᶠ n in atTop, (X n).Nonempty)
    (ha : Tendsto (fun n => Wt γ n (X n) / Ssum γ n) atTop (𝓝 0)) :
    (fun n => phi γ n (X n)) ~[atTop] (fun n => Wt γ n (X n)) := by
  have hγ1 : 1 < γ := by linarith
  have hr : Tendsto (fun n => Wt γ n (X n) / Ssum γ n + wmax γ n / Ssum γ n
      + Cγ γ * (Wt γ n (X n) / Ssum γ n) ^ (γ - 2)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => (Wt γ n (X n) / Ssum γ n) ^ (γ - 2)) atTop (𝓝 0) := by
      have := ha.rpow_const (p := γ - 2) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    simpa using (ha.add (wmax_div_S_tendsto h2)).add (hp.const_mul (Cγ γ))
  refine isEquivalent_of_rel (Eventually.of_forall fun n => ?_) hr ?_
  · exact Finset.sum_nonneg fun i _ => (wt_pos hγ1 i).le
  · filter_upwards [eventually_ge_atTop 1, hX] with n hn hXn
    obtain ⟨hlo, hhi⟩ := whalo h2 h3 hn hXn
    have hW := W_pos hγ1 hXn
    have hS := S_pos hγ1 hn
    have : 0 ≤ Wt γ n (X n) / Ssum γ n := by positivity
    rw [abs_le]
    constructor <;> nlinarith

/-- A choice of `θ ∈ (0,1]` making `C θ^a` small, for `a > 0`. -/
theorem exists_theta {C a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ C * θ ^ a ≤ ε := by
  have hlim : Tendsto (fun θ : ℝ => C * θ ^ a) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto).const_mul C
    simpa [Real.zero_rpow ha.ne'] using this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (ge_mem_nhds hε))
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) one_pos)]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- `M(X) > 0` for nonempty `X` and `n ≥ 1`. -/
theorem Mval_pos (h2 : 2 < γ) (h3 : γ < 3) {n : ℕ} (hn : 1 ≤ n) {X : Finset (Fin n)}
    (hX : X.Nonempty) : 0 < Mval γ n X := by
  have hγ1 : 1 < γ := by linarith
  have := W_pos hγ1 hX
  have := S_pos hγ1 hn
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 3 - γ by linarith)
  unfold Mval; positivity

/-- **Lemma `lemma:whaloweight`** (the asymptotic passages "where the first
quantity tends to 0 by hypothesis (a) ... `L ∼ M`", "`W = o(M)`",
"`E_1 = o(M)`", "`E_2 = o(M)`", "By Steps 4 and 5 ... `H ∼ M`"): for
nonempty sets `X_n` with (a) `W/S → 0`, (b) `w_max W/S → ∞` and
(c) `max_{x∈X_n} w_x = o(W(X_n))` (stated as: for every `ε > 0`,
eventually every `x ∈ X_n` has `w_x ≤ ε W(X_n)`),
`H(X_n) = E[W(∂X_n)] ∼ M(X_n) = Γ(3-γ) S (W/S)^(γ-2)`.
Derived from Lemma `lemma:uniform` (`HaloAssembly.uniform`), whose error
terms collect exactly the quantities shown to vanish in Steps 4 and 5. -/
theorem whaloweight_equiv (h2 : 2 < γ) (h3 : γ < 3) (X : ∀ n : ℕ, Finset (Fin n))
    (hX : ∀ᶠ n in atTop, (X n).Nonempty)
    (ha : Tendsto (fun n => Wt γ n (X n) / Ssum γ n) atTop (𝓝 0))
    (hb : Tendsto (fun n => wmax γ n * Wt γ n (X n) / Ssum γ n) atTop atTop)
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ X n, wt γ n x ≤ ε * Wt γ n (X n)) :
    (fun n => Hw γ n (X n)) ~[atTop] (fun n => Mval γ n (X n)) := by
  set a := min (3 - γ) ((γ - 2) / 2) with ha_def
  have ha0 : 0 < a := lt_min (by linarith) (by linarith)
  have hb0 : 0 < (γ - 2) / (γ - 1) := div_pos (by linarith) (by linarith)
  refine isEquivalent_of_eps ?_ fun ε hε => ?_
  · filter_upwards [eventually_ge_atTop 1, hX] with n hn hXn using (Mval_pos h2 h3 hn hXn).le
  obtain ⟨θ, hθ0, hθ1, hθC⟩ := exists_theta (C := Cunif γ) ha0 (half_pos hε)
  have hn' : ∀ᶠ n : ℕ in atTop, Cunif γ * (n : ℝ) ^ (-((γ - 2) / (γ - 1))) ≤ ε / 2 := by
    have := (tendsto_npow_neg hb0).const_mul (Cunif γ)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop 1, ha.eventually (ge_mem_nhds hθ0),
    hb.eventually_ge_atTop (1 / θ), hc θ hθ0, hn', hX] with n hn h1 h2' h3' h4 hXn
  have hu := (uniform h2 h3 hn hθ0 hθ1 hXn h1 (by simpa [mul_div_assoc] using h2')
    (Finset.sup'_le _ _ h3')).2
  have hM := Mval_pos h2 h3 hn hXn
  refine le_trans hu (mul_le_mul_of_nonneg_right ?_ hM.le)
  linarith

/-- **Remark `rem:whaloweight-hyp`**: the single condition
`w_max = o(W(X_n))` implies hypotheses (b) `w_max W/S → ∞` (because
eventually `W ≥ w_max`, so `w_max W/S ≥ w_max²/S ≥ n^((3-γ)/(γ-1))/K`
with `K = (γ-1)/(γ-2)`) and (c) of Lemma `lemma:whaloweight`
(because `w_x ≤ w_max`). -/
theorem whaloweight_hyp (h2 : 2 < γ) (h3 : γ < 3) (X : ∀ n : ℕ, Finset (Fin n))
    (hw : (fun n => wmax γ n) =o[atTop] (fun n => Wt γ n (X n))) :
    Tendsto (fun n => wmax γ n * Wt γ n (X n) / Ssum γ n) atTop atTop ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ X n, wt γ n x ≤ ε * Wt γ n (X n) := by
  have hγ1 : 1 < γ := by linarith
  have hWn : ∀ n, 0 ≤ Wt γ n (X n) := fun n => Finset.sum_nonneg fun i _ => (wt_pos hγ1 i).le
  have hwm : ∀ n, 0 ≤ wmax γ n := fun n => by unfold wmax; positivity
  have hle : ∀ ε > 0, ∀ᶠ n in atTop, wmax γ n ≤ ε * Wt γ n (X n) := fun ε hε => by
    filter_upwards [isLittleO_iff.1 hw hε] with n hn
    rwa [Real.norm_of_nonneg (hwm n), Real.norm_of_nonneg (hWn n)] at hn
  refine ⟨?_, fun ε hε => ?_⟩
  · set K := (γ - 1) / (γ - 2) with hK
    have hK0 : 0 < K := div_pos (by linarith) (by linarith)
    have hq : 0 < (3 - γ) / (γ - 1) := div_pos (by linarith) (by linarith)
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_npow_atTop hq).atTop_div_const hK0)
    filter_upwards [eventually_ge_atTop 1, hle 1 one_pos] with n hn hwW
    rw [one_mul] at hwW
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hS := S_pos hγ1 hn
    have hSK := S_le h2 hn
    have hsq : wmax γ n * wmax γ n = (n : ℝ) ^ ((3 - γ) / (γ - 1)) * n := by
      have : γ - 1 ≠ 0 := by linarith
      unfold wmax
      rw [← Real.rpow_add hn0, ← Real.rpow_add_one hn0.ne']
      congr 1; field_simp; ring
    calc (n : ℝ) ^ ((3 - γ) / (γ - 1)) / K
        = wmax γ n * wmax γ n / (K * n) := by rw [hsq]; field_simp
      _ ≤ wmax γ n * wmax γ n / Ssum γ n :=
          div_le_div_of_nonneg_left (by have := hwm n; positivity) hS hSK
      _ ≤ wmax γ n * Wt γ n (X n) / Ssum γ n := by
          gcongr; exact hwm n
  · filter_upwards [hle ε hε] with n hn x _
    exact le_trans (wt_le_wmax hγ1 x) hn

/-- The set of the vertices with (1-based) indices between `i₁` and `i₂`. -/
def Xint (i1 i2 : ℕ → ℕ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => i1 n ≤ x.val + 1 ∧ x.val + 1 ≤ i2 n

/-- Remark `rem:whaloweight-hyp`: the set of vertices with indices in `[i₁, i₂]`
has `i₂ - i₁ + 1` elements. -/
theorem Xint_card (i1 i2 : ℕ → ℕ) (n : ℕ) (h1 : 1 ≤ i1 n) (h2n : i2 n ≤ n) :
    (Xint i1 i2 n).card = i2 n + 1 - i1 n := by
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Xint i1 i2 n).map Fin.valEmbedding = Finset.Ico (i1 n - 1) (i2 n) := by
    ext k
    simp only [Xint, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; omega
    · rintro ⟨hk1, hk2⟩; exact ⟨⟨k, by omega⟩, ⟨by simp only; omega, by simp only; omega⟩, rfl⟩
  rw [this, Nat.card_Ico]; omega

/-- **Remark `rem:whaloweight-hyp`, last sentence**: condition (c) of
Lemma `lemma:whaloweight` holds whenever `X_n` consists of all vertices
with indices between `i₁` and `i₂` (`1 ≤ i₁ ≤ i₂ ≤ n`) with `i₁ = o(i₂)`.
(Indeed `max w_x / W ≤ (i₂/i₁)^ρ / (i₂ - i₁ + 1) ≤ 2 (i₁/i₂)^(1-ρ) → 0`,
`ρ = 1/(γ-1) < 1`.) -/
theorem interval_hyp_c (h2 : 2 < γ) (i1 i2 : ℕ → ℕ) (h1 : ∀ n, 1 ≤ i1 n)
    (h12 : ∀ n, i1 n ≤ i2 n) (h2n : ∀ n, i2 n ≤ n)
    (ho : (fun n => (i1 n : ℝ)) =o[atTop] (fun n => (i2 n : ℝ))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Xint i1 i2 n, wt γ n x ≤ ε * Wt γ n (Xint i1 i2 n) := by
  intro ε hε
  set ρ := 1 / (γ - 1) with hρ
  have hρ0 : 0 < ρ := div_pos one_pos (by linarith)
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  have hr : Tendsto (fun n => (i1 n : ℝ) / i2 n) atTop (𝓝 0) := ho.tendsto_div_nhds_zero
  have hr' : Tendsto (fun n => 2 * ((i1 n : ℝ) / i2 n) ^ (1 - ρ)) atTop (𝓝 0) := by
    have := (hr.rpow_const (p := 1 - ρ) (Or.inr (by linarith))).const_mul 2
    rwa [Real.zero_rpow (by linarith), mul_zero] at this
  filter_upwards [hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hr'.eventually (ge_mem_nhds hε)] with n hhalf hsmall x hx
  have hi1 : (1 : ℝ) ≤ i1 n := by exact_mod_cast h1 n
  have hi12 : (i1 n : ℝ) ≤ i2 n := by exact_mod_cast h12 n
  have hi2n : (i2 n : ℝ) ≤ n := by exact_mod_cast h2n n
  have hi2 : 0 < (i2 n : ℝ) := by linarith
  have hn : 0 < (n : ℝ) := by linarith
  set r := (i1 n : ℝ) / i2 n with hr_def
  have hr0 : 0 < r := by positivity
  set B := ((n : ℝ) / i2 n) ^ ρ with hB_def
  have hB : 0 < B := by positivity
  set t := r ^ ρ with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hr0 _
  simp only [Xint, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  -- upper bound on `w_x`: `w_x ≤ (n/i₁)^ρ = B / r^ρ`
  have hwx : wt γ n x ≤ B / t := by
    have h0 : wt γ n x ≤ ((n : ℝ) / i1 n) ^ ρ := by
      unfold wt
      refine Real.rpow_le_rpow (by positivity) ?_ hρ0.le
      refine div_le_div_of_nonneg_left hn.le (by linarith) ?_
      exact_mod_cast hx.1
    have heq : ((n : ℝ) / i1 n) = (n / i2 n) / r := by
      rw [hr_def]; field_simp
    rwa [heq, Real.div_rpow (by positivity) hr0.le] at h0
  -- lower bound on `W`: `W ≥ (i₂ - i₁ + 1) B ≥ (i₂/2) B`
  have hW : ((i2 n : ℝ) / 2) * B ≤ Wt γ n (Xint i1 i2 n) := by
    have hsum : ((Xint i1 i2 n).card : ℝ) * B ≤ Wt γ n (Xint i1 i2 n) := by
      have := Finset.card_nsmul_le_sum (Xint i1 i2 n) (wt γ n) B (fun y hy => by
        simp only [Xint, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        unfold wt
        refine Real.rpow_le_rpow (by positivity) ?_ hρ0.le
        refine div_le_div_of_nonneg_left hn.le (by positivity) ?_
        exact_mod_cast hy.2)
      rw [nsmul_eq_mul] at this
      exact this
    have hc : (i2 n : ℝ) / 2 ≤ (Xint i1 i2 n).card := by
      rw [Xint_card i1 i2 n (h1 n) (h2n n), Nat.cast_sub (by have := h12 n; omega)]
      push_cast
      have : (i1 n : ℝ) ≤ i2 n / 2 := by
        have := (div_le_iff₀ hi2).1 hhalf; linarith
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hc hB.le) hsum
  -- `2 r^(1-ρ) = 2 r / t ≤ ε` and `r i₂ = i₁ ≥ 1`
  have hrt : r ^ (1 - ρ) = r / t := by
    rw [Real.rpow_sub hr0, Real.rpow_one]
  rw [hrt] at hsmall
  have hri : r * i2 n = i1 n := by rw [hr_def]; field_simp
  calc wt γ n x ≤ B / t := hwx
    _ ≤ B * (r * i2 n) / t := by
        rw [hri]; gcongr; calc B = B * 1 := (mul_one B).symm
          _ ≤ B * i1 n := by gcongr
    _ = (i2 n / 2 * B) * (2 * (r / t)) := by field_simp
    _ ≤ (i2 n / 2 * B) * ε := by gcongr
    _ ≤ ε * Wt γ n (Xint i1 i2 n) := by rw [mul_comm]; gcongr

end halo

/-! ### The certified clique: Theorem `thm:maincliquehalo` and
Corollary `cor:certified-halo-weight`

The facts about `C̄_n` established elsewhere (Lemma `lemma:W`) enter
through the single hypothesis `W(C̄_n) ∼ S^((4-γ)/2)` (together with
nonemptiness); `W(C̄_n)/S → 0`, `w_max = o(W(C̄_n))` and
`W(C̄_n) = Θ(n^((4-γ)/2))` are derived from it, and `S ∼ (γ-1)/(γ-2) n`
is `S_equiv`. -/

section certified

variable {γ : ℝ}

/-- The constant `K = (γ-1)/(γ-2)` of `eqn:S`. -/
noncomputable def Kc (γ : ℝ) : ℝ := (γ - 1) / (γ - 2)

/-- The exponent `1 - (γ-2)²/2` of Corollary `cor:certified-halo-weight`. -/
noncomputable def eM (γ : ℝ) : ℝ := 1 - (γ - 2) ^ 2 / 2

/-- `K = (γ-1)/(γ-2) > 0` (constant of `eqn:S`). -/
theorem Kc_pos (h2 : 2 < γ) : 0 < Kc γ := div_pos (by linarith) (by linarith)

/-- `S ≥ 0` (indeed `S ≥ n`, setup of Lemma `lemma:whalo`). -/
theorem S_nonneg (h2 : 2 < γ) (n : ℕ) : 0 ≤ Ssum γ n :=
  le_trans (Nat.cast_nonneg n) (n_le_S (by linarith))

/-- Lemma `lemma:W` consequence: from `W ∼ S^((4-γ)/2)` and `eqn:S`,
`W ∼ K^((4-γ)/2) n^((4-γ)/2)`. -/
theorem W_equiv_npow (h2 : 2 < γ) {Wc : ℕ → ℝ}
    (hW : Wc ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    Wc ~[atTop] (fun n : ℕ => Kc γ ^ ((4 - γ) / 2) * (n : ℝ) ^ ((4 - γ) / 2)) := by
  have h := hW.trans ((S_equiv h2).rpow (fun n => by
    have := Kc_pos h2; unfold Kc at this; positivity) (r := (4 - γ) / 2))
  have hK0 : 0 ≤ (γ - 1) / (γ - 2) := (Kc_pos h2).le
  refine h.congr_right (Eventually.of_forall fun n => ?_)
  show ((γ - 1) / (γ - 2) * (n : ℝ)) ^ ((4 - γ) / 2)
    = Kc γ ^ ((4 - γ) / 2) * (n : ℝ) ^ ((4 - γ) / 2)
  rw [Real.mul_rpow hK0 (Nat.cast_nonneg n)]
  rfl

/-- `n^((4-γ)/2) = O(W)` (lower half of `W(C̄_n) = Θ(n^((4-γ)/2))`). -/
theorem npow_isBigO_W (h2 : 2 < γ) {Wc : ℕ → ℝ}
    (hW : Wc ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    (fun n : ℕ => (n : ℝ) ^ ((4 - γ) / 2)) =O[atTop] Wc := by
  refine IsBigO.trans ?_ (W_equiv_npow h2 hW).isBigO_symm
  have hK : 0 < Kc γ ^ ((4 - γ) / 2) := Real.rpow_pos_of_pos (Kc_pos h2) _
  refine IsBigO.of_bound (Kc γ ^ ((4 - γ) / 2))⁻¹ (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hK, ← mul_assoc,
    inv_mul_cancel₀ hK.ne', one_mul]

/-- `W(C̄_n) → ∞`. -/
theorem W_tendsto_atTop (h2 : 2 < γ) (h3 : γ < 3) {Wc : ℕ → ℝ}
    (hW : Wc ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) : Tendsto Wc atTop atTop :=
  hW.symm.tendsto_atTop ((tendsto_rpow_atTop (by linarith)).comp (S_tendsto_atTop h2))

/-- Lemma `lemma:W` consequence: `W(C̄_n)/S → 0`
(`W/S ∼ S^((4-γ)/2 - 1) = S^(-(γ-2)/2) → 0`). -/
theorem certified_ratio_tendsto (h2 : 2 < γ) {Wc : ℕ → ℝ}
    (hW : Wc ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    Tendsto (fun n => Wc n / Ssum γ n) atTop (𝓝 0) := by
  have hdiv := hW.div (IsEquivalent.refl (u := fun n => Ssum γ n))
  have hlim : Tendsto (fun n => Ssum γ n ^ (-((γ - 2) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (S_tendsto_atTop h2)
  refine hdiv.symm.tendsto_nhds (hlim.congr' ?_)
  filter_upwards [S_pos' h2] with n hS
  simp only [Pi.div_apply]
  rw [← Real.rpow_sub_one hS.ne']
  congr 1; ring

/-- Proof of Corollary `cor:certified-halo-weight`: `w_max = o(W(C̄_n))`,
because `1/(γ-1) < (4-γ)/2` (equivalent to `(γ-2)(3-γ) > 0`) and
`W(C̄_n) = Θ(n^((4-γ)/2))`. -/
theorem certified_wmax_isLittleO (h2 : 2 < γ) (h3 : γ < 3) {Wc : ℕ → ℝ}
    (hW : Wc ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    (fun n => wmax γ n) =o[atTop] Wc := by
  have hlt : 1 / (γ - 1) < (4 - γ) / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  exact (npow_isLittleO hlt).trans_isBigO (npow_isBigO_W h2 hW)

/-- **Theorem `thm:maincliquehalo`**: for any sequence of nonempty
(deterministic) sets `C̄_n` with `W(C̄_n) ∼ S^((4-γ)/2)` (Lemma `lemma:W`),
`E|∂C̄_n| = φ(C̄_n) ∼ W(C̄_n)`. -/
theorem maincliquehalo (h2 : 2 < γ) (h3 : γ < 3) (Cbar : ∀ n : ℕ, Finset (Fin n))
    (hCne : ∀ᶠ n in atTop, (Cbar n).Nonempty)
    (hW : (fun n => Wt γ n (Cbar n)) ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    (fun n => phi γ n (Cbar n)) ~[atTop] (fun n => Wt γ n (Cbar n)) :=
  whalo_equiv h2 h3 Cbar hCne (certified_ratio_tendsto h2 hW)

/-- Closed form of `M(C̄_n)` (last step of Corollary
`cor:certified-halo-weight` and of the proof of Theorem
`thm:central-halo-weight`): if `W(C̄_n) ∼ S^((4-γ)/2)` then
`Γ(3-γ) S (W/S)^(γ-2) ∼ Γ(3-γ) K^(1-(γ-2)²/2) n^(1-(γ-2)²/2)`, with
`K = (γ-1)/(γ-2)`. -/
theorem Mval_equiv_closed (h2 : 2 < γ) (h3 : γ < 3) (Cbar : ∀ n : ℕ, Finset (Fin n))
    (hW : (fun n => Wt γ n (Cbar n)) ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    (fun n => Mval γ n (Cbar n)) ~[atTop]
      (fun n : ℕ => Real.Gamma (3 - γ) * Kc γ ^ eM γ * (n : ℝ) ^ eM γ) := by
  set G := Real.Gamma (3 - γ)
  set q := (4 - γ) / 2
  have hS0 := S_nonneg (γ := γ) h2
  -- `M = (Γ S) * (W/S)^(γ-2)`
  have hratio : (fun n => Wt γ n (Cbar n) / Ssum γ n) ~[atTop]
      (fun n => Ssum γ n ^ q / Ssum γ n) :=
    hW.div (IsEquivalent.refl (u := fun n => Ssum γ n))
  have h1 : (fun n => Mval γ n (Cbar n)) ~[atTop]
      (fun n => G * Ssum γ n) * (fun n => Ssum γ n ^ q / Ssum γ n) ^ (γ - 2) :=
    (IsEquivalent.refl (u := fun n => G * Ssum γ n)).mul
      (hratio.rpow (fun n => by have := hS0 n; positivity) (r := γ - 2))
  -- `Γ S (S^q/S)^(γ-2) = Γ S^e`
  have h2' : (fun n => Mval γ n (Cbar n)) ~[atTop] (fun n => G * Ssum γ n ^ eM γ) := by
    refine h1.congr_right ?_
    filter_upwards [S_pos' h2] with n hS
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← Real.rpow_sub_one hS.ne', ← Real.rpow_mul hS.le, mul_assoc,
      ← Real.rpow_one_add' hS.le]
    · simp only [eM, q]; ring_nf
    · simp only [q]; ring_nf; nlinarith
  refine h2'.trans ?_
  have h3' := (IsEquivalent.refl (u := fun _ : ℕ => G)).mul ((S_equiv h2).rpow (fun n => by
    have := Kc_pos h2; unfold Kc at this; positivity) (r := eM γ))
  have hK0 : 0 ≤ (γ - 1) / (γ - 2) := (Kc_pos h2).le
  refine h3'.congr_right (Eventually.of_forall fun n => ?_)
  show G * ((γ - 1) / (γ - 2) * (n : ℝ)) ^ eM γ = G * Kc γ ^ eM γ * (n : ℝ) ^ eM γ
  rw [Real.mul_rpow hK0 (Nat.cast_nonneg n), Kc]
  ring

/-- **Corollary `cor:certified-halo-weight`**: for any sequence of
nonempty sets `C̄_n` with `W(C̄_n) ∼ S^((4-γ)/2)` (Lemma `lemma:W`),
`E[W(∂C̄_n)] = H(C̄_n) ∼ Γ(3-γ) S (W(C̄_n)/S)^(γ-2)
 ∼ Γ(3-γ) ((γ-1)/(γ-2))^(1-(γ-2)²/2) n^(1-(γ-2)²/2)`. -/
theorem certified_halo_weight (h2 : 2 < γ) (h3 : γ < 3) (Cbar : ∀ n : ℕ, Finset (Fin n))
    (hCne : ∀ᶠ n in atTop, (Cbar n).Nonempty)
    (hW : (fun n => Wt γ n (Cbar n)) ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2))) :
    (fun n => Hw γ n (Cbar n)) ~[atTop] (fun n => Mval γ n (Cbar n)) ∧
      (fun n => Mval γ n (Cbar n)) ~[atTop]
        (fun n : ℕ => Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2)
          * (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) := by
  obtain ⟨hb, hc⟩ := whaloweight_hyp h2 h3 Cbar (certified_wmax_isLittleO h2 h3 hW)
  exact ⟨whaloweight_equiv h2 h3 Cbar hCne (certified_ratio_tendsto h2 hW) hb hc,
    Mval_equiv_closed h2 h3 Cbar hW⟩

end certified

/-! ### Generic convergence in probability (Chebyshev and Markov steps) -/

section prob

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Squeeze for measures: `μ(A_n) ≤ ofReal (r_n)` eventually with
`r_n → 0` gives `μ(A_n) → 0`. -/
theorem measure_tendsto_zero_of_le {A : ℕ → Set Ω} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ᶠ n in atTop, μ (A n) ≤ ENNReal.ofReal (r n)) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) h

/-- **Chebyshev law of large numbers** (generic form of the Chebyshev
steps of Theorems `thm:central-halo-size` and `thm:central-halo-weight`):
if `X_n ∈ L²`, `E[X_n] ≠ 0` eventually and `Var(X_n)/E[X_n]² → 0`, then
`X_n / E[X_n] → 1` in probability. Uses mathlib's Chebyshev inequality
`ProbabilityTheory.meas_ge_le_variance_div_sq`. -/
theorem tendstoInMeasure_div_mean {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ)
    (hm : ∀ᶠ n in atTop, μ[X n] ≠ 0)
    (hvar : Tendsto (fun n => variance (X n) μ / (μ[X n]) ^ 2) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω => X n ω / μ[X n]) atTop (fun _ => 1) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine measure_tendsto_zero_of_le (by simpa using hvar.div_const (ε ^ 2)) ?_
  filter_upwards [hm] with n hn
  have hc : 0 < ε * |μ[X n]| := mul_pos hε (abs_pos.2 hn)
  calc μ {ω | ε ≤ dist (X n ω / μ[X n]) 1}
      ≤ μ {ω | ε * |μ[X n]| ≤ |X n ω - μ[X n]|} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
        have : X n ω / μ[X n] - 1 = (X n ω - μ[X n]) / μ[X n] := by field_simp
        rw [this, abs_div, le_div_iff₀ (abs_pos.2 hn)] at hω
        exact hω
    _ ≤ ENNReal.ofReal (variance (X n) μ / (ε * |μ[X n]|) ^ 2) :=
        meas_ge_le_variance_div_sq (hX n) hc
    _ = ENNReal.ofReal (variance (X n) μ / (μ[X n]) ^ 2 / ε ^ 2) := by
        congr 1; rw [mul_pow, sq_abs]; field_simp

/-- **Markov step** (generic form of "By Markov's inequality,
`R/W(C̄_n) → 0` in probability" and of the same step for `R^(w)/M`):
if `E|R_n| = o(c_n)` with `c_n > 0`, then `R_n / c_n → 0` in probability. -/
theorem tendstoInMeasure_zero_of_integral_abs {R : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hR : ∀ n, Integrable (R n) μ) (hc : ∀ᶠ n in atTop, 0 < c n)
    (h : (fun n => ∫ ω, |R n ω| ∂μ) =o[atTop] c) :
    TendstoInMeasure μ (fun n ω => R n ω / c n) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hlim : Tendsto (fun n => (∫ ω, |R n ω| ∂μ) / c n / ε) atTop (𝓝 0) := by
    simpa using h.tendsto_div_nhds_zero.div_const ε
  refine measure_tendsto_zero_of_le hlim ?_
  filter_upwards [hc] with n hcn
  have hεc : 0 < ε * c n := mul_pos hε hcn
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun ω => abs_nonneg (R n ω)) (hR n).abs (ε * c n)
  have hset : {ω | ε ≤ dist (R n ω / c n) 0} = {ω | ε * c n ≤ |R n ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_of_pos hcn,
      le_div_iff₀ hcn]
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_div, mul_comm (c n) ε, le_div_iff₀ hεc, mul_comm]
  exact hmk

omit [IsProbabilityMeasure μ] in
/-- Deterministic step: if `|A_n ω| ≤ a_n` for all `ω` and `a_n = o(c_n)`,
`c_n > 0`, then `A_n / c_n → 0` in probability. -/
theorem tendstoInMeasure_zero_of_bound {A : ℕ → Ω → ℝ} {a c : ℕ → ℝ}
    (hA : ∀ n ω, |A n ω| ≤ a n) (hc : ∀ᶠ n in atTop, 0 < c n) (h : a =o[atTop] c) :
    TendstoInMeasure μ (fun n ω => A n ω / c n) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc, h.tendsto_div_nhds_zero.eventually (gt_mem_nhds hε)] with n hcn hlt
  symm
  convert measure_empty (μ := μ)
  ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_div, abs_of_pos hcn,
    Set.mem_empty_iff_false, iff_false, not_le]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hA n ω) hcn.le) hlt

omit [IsProbabilityMeasure μ] in
/-- Sum of limits in probability (constant limits). -/
theorem TendstoInMeasure_add_const {U V : ℕ → Ω → ℝ} {a b : ℝ}
    (hU : TendstoInMeasure μ U atTop (fun _ => a)) (hV : TendstoInMeasure μ V atTop (fun _ => b)) :
    TendstoInMeasure μ (fun n ω => U n ω + V n ω) atTop (fun _ => a + b) := by
  rw [tendstoInMeasure_iff_dist] at hU hV ⊢
  intro ε hε
  have hsum := (hU (ε / 2) (half_pos hε)).add (hV (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
  by_contra hc
  push Not at hc
  have : |U n ω + V n ω - (a + b)| ≤ |U n ω - a| + |V n ω - b| := by
    rw [show U n ω + V n ω - (a + b) = (U n ω - a) + (V n ω - b) by ring]
    exact abs_add_le _ _
  linarith [hc.1, hc.2]

omit [IsProbabilityMeasure μ] in
/-- Scaling by a deterministic factor tending to `1`: if `U_n → 1` in
probability and `d_n → 1`, then `d_n U_n → 1` in probability. -/
theorem TendstoInMeasure_mul_one {U : ℕ → Ω → ℝ} {d : ℕ → ℝ}
    (hU : TendstoInMeasure μ U atTop (fun _ => 1)) (hd : Tendsto d atTop (𝓝 1)) :
    TendstoInMeasure μ (fun n ω => d n * U n ω) atTop (fun _ => 1) := by
  rw [tendstoInMeasure_iff_dist] at hU ⊢
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hU (ε / 4) hε4)
    (Eventually.of_forall fun _ => zero_le) ?_
  have hd1 : ∀ᶠ n in atTop, |d n - 1| < min (ε / 2) 1 :=
    (Metric.tendsto_nhds.1 hd) _ (lt_min (half_pos hε) one_pos)
  filter_upwards [hd1] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  by_contra hc
  push Not at hc
  have hd2 : |d n| ≤ 2 := by
    have := lt_of_lt_of_le hn (min_le_right _ _)
    rw [abs_lt] at this; rw [abs_le]; constructor <;> linarith
  have hd3 : |d n - 1| < ε / 2 := lt_of_lt_of_le hn (min_le_left _ _)
  have : |d n * U n ω - 1| ≤ |d n| * |U n ω - 1| + |d n - 1| := by
    rw [show d n * U n ω - 1 = d n * (U n ω - 1) + (d n - 1) by ring, ← abs_mul]
    exact abs_add_le _ _
  have : |d n| * |U n ω - 1| ≤ 2 * (ε / 4) :=
    mul_le_mul hd2 hc.le (abs_nonneg _) (by norm_num)
  linarith

omit [IsProbabilityMeasure μ] in
/-- If `X_n/E[X_n] → 1` in probability and `E[X_n] ∼ c_n` with `c_n > 0`,
then `X_n/c_n → 1` in probability. -/
theorem tendstoInMeasure_div_of_equiv {X : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hX : TendstoInMeasure μ (fun n ω => X n ω / μ[X n]) atTop (fun _ => 1))
    (hc : ∀ᶠ n in atTop, 0 < c n) (hE : (fun n => μ[X n]) ~[atTop] c) :
    TendstoInMeasure μ (fun n ω => X n ω / c n) atTop (fun _ => 1) := by
  have hd : Tendsto (fun n => μ[X n] / c n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hc.mono fun n h => h.ne')).1 hE
  refine (TendstoInMeasure_mul_one hX hd).congr' ?_ (ae_eq_refl _)
  filter_upwards [hc, hE.eventually_pos hc] with n hcn hEn
  refine Eventually.of_forall fun ω => ?_
  field_simp

omit [IsProbabilityMeasure μ] in
/-- Final assembly of both laws of large numbers: if `H_n = U_n + R_n`,
`U_n/c_n → 1` and `R_n/c_n → 0` in probability, `c_n > 0` and
`E[H_n] ∼ c_n`, then `H_n/E[H_n] → 1` in probability. -/
theorem lln_of_parts {Hs U R : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hdec : ∀ n ω, Hs n ω = U n ω + R n ω) (hc : ∀ᶠ n in atTop, 0 < c n)
    (hU : TendstoInMeasure μ (fun n ω => U n ω / c n) atTop (fun _ => 1))
    (hR : TendstoInMeasure μ (fun n ω => R n ω / c n) atTop (fun _ => 0))
    (hE : (fun n => μ[Hs n]) ~[atTop] c) :
    TendstoInMeasure μ (fun n ω => Hs n ω / μ[Hs n]) atTop (fun _ => 1) := by
  have hsum := TendstoInMeasure_add_const hU hR
  rw [add_zero] at hsum
  have hHc : TendstoInMeasure μ (fun n ω => Hs n ω / c n) atTop (fun _ => 1) :=
    hsum.congr_left fun n => ae_of_all _ fun ω => by simp only [hdec, add_div]
  have hd : Tendsto (fun n => c n / μ[Hs n]) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((hE.eventually_pos hc).mono fun n h => h.ne')).1 hE.symm
  refine (TendstoInMeasure_mul_one hHc hd).congr' ?_ (ae_eq_refl _)
  filter_upwards [hc, hE.eventually_pos hc] with n hcn hEn
  refine Eventually.of_forall fun ω => ?_
  field_simp

end prob

/-! ### Theorems `thm:central-halo-size` and `thm:central-halo-weight`:
the asymptotic combination

The random variables are abstract functions on a probability space; the
decompositions `|∂C_n| = A + B + R` and `W(∂C_n) = W(∂C̄_n) + R^(w)`, the
expectation identities, the variance bounds, the bounds coming from the
union bound and `eq:greedy-independence`, and the orders of
`E|D_n|`, `E[∑_{j∈D_n} w_j]` (`eq:Dn-size`, `eq:Dn-weight`), `i_max`,
`h_n - i_max`, `w_{h_n+1}` and `(1/S) ∑_{i>h_n} w_i²` are hypotheses.
Everything else (the exponent comparisons, the `o(·)` and `∼`
bookkeeping, Chebyshev and Markov) is proved. -/

section central

open MeasureTheory ProbabilityTheory

variable {γ : ℝ}

/-- `S = O(n)` (from `eqn:S-sharp`). -/
theorem S_isBigO (h2 : 2 < γ) :
    (fun n => Ssum γ n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  refine IsBigO.of_bound ((γ - 1) / (γ - 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (S_nonneg h2 n), Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact S_le h2 hn

/-- Proofs of Theorems `thm:central-halo-size` and `thm:central-halo-weight`:
`O(√i_max) + O(√(S i_max)) = O(n^((5-γ)/4))` when `i_max = O(n^((3-γ)/2))`
(using `S = O(n)` and `(1 + (3-γ)/2)/2 = (5-γ)/4`). -/
theorem Dn_isBigO (h2 : 2 < γ) {imax ED EDw : ℕ → ℝ}
    (himax : imax =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)))
    (hED : ED =O[atTop] (fun n => √(imax n)))
    (hEDw : EDw =O[atTop] (fun n => √(Ssum γ n * imax n))) :
    ED =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 - γ) / 4)) ∧
      EDw =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((5 - γ) / 4)) := by
  constructor
  · exact (hED.trans (sqrt_isBigO himax)).trans (npow_isBigO (by linarith))
  · have := sqrt_isBigO (npow_mul_isBigO (S_isBigO h2) himax)
    exact (hEDw.trans this).trans (npow_isBigO (le_of_eq (by ring)))

/-- `n^p = O(f)` when `f ∼ C n^p` with `C > 0`. -/
theorem npow_isBigO_of_equiv {f : ℕ → ℝ} {C p : ℝ} (hC : 0 < C)
    (h : f ~[atTop] (fun n : ℕ => C * (n : ℝ) ^ p)) :
    (fun n : ℕ => (n : ℝ) ^ p) =O[atTop] f := by
  refine IsBigO.trans ?_ h.isBigO_symm
  refine IsBigO.of_bound C⁻¹ (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hC, ← mul_assoc,
    inv_mul_cancel₀ hC.ne', one_mul]

/-- `E|R_n|` is `O` of any upper bound on it (bookkeeping for the error
terms of Theorems `thm:central-halo-size` and `thm:central-halo-weight`). -/
theorem integral_isBigO_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : ℕ → Ω → ℝ} {u : ℕ → ℝ} (h : ∀ n, ∫ ω, |R n ω| ∂μ ≤ u n) :
    (fun n => ∫ ω, |R n ω| ∂μ) =O[atTop] u := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _), one_mul]
  exact le_trans (h n) (le_abs_self _)

/-- `|E[R]| ≤ E|R|`, used for `|E[R]| ≤ E|R| = o(·)` in the proofs of
Theorems `thm:central-halo-size` and `thm:central-halo-weight`. -/
theorem integral_isBigO_integral_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (R : ℕ → Ω → ℝ) :
    (fun n => ∫ ω, R n ω ∂μ) =O[atTop] (fun n => ∫ ω, |R n ω| ∂μ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _), one_mul]
  exact norm_integral_le_integral_norm _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Theorem `thm:central-halo-size`** (asymptotic combination of its
proof). Notation: `Hs n = |∂C_n|`, decomposed as `A + B + R`
(`eq:halo-decompose`); `a n = h_n - i_max`; `ED`, `EY`, `EDw` stand for
`E|D_n|`, `E[Y_n]`, `E[∑_{j∈D_n} w_j]`; `ECw n = E[W(C_n)]`.
Hypotheses (model-specific): `W(C̄_n) ∼ S^((4-γ)/2)` (Lemma `lemma:W`);
`0 ≤ A ≤ h_n - i_max = O(n^(3-γ))`; `E|∂C̄_n| = (h_n - i_max) + E[B]`;
`Var(B) ≤ E[B]` (independent indicators); `E|R| ≤ E|D_n| + E[Y_n]`
(`eq:R-bound`); `E[Y_n] ≤ E[∑_{j∈D_n} w_j]` (union bound and
`eq:greedy-independence`); `i_max = O(n^((3-γ)/2))`, `eq:Dn-size`,
`eq:Dn-weight`; `E[W(C_n)] ∼ W(C̄_n)` (Theorem `thm:clique-weight`).
Conclusions: `E|∂C_n| ∼ W(C̄_n)`, `E|∂C_n| ∼ E[W(C_n)]`, and
`|∂C_n|/E|∂C_n| → 1` in probability. -/
theorem central_halo_size (h2 : 2 < γ) (h3 : γ < 3)
    (Cbar : ∀ n : ℕ, Finset (Fin n)) (hCne : ∀ᶠ n in atTop, (Cbar n).Nonempty)
    (hW : (fun n => Wt γ n (Cbar n)) ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2)))
    (Hs A B R : ℕ → Ω → ℝ) (hdec : ∀ n ω, Hs n ω = A n ω + B n ω + R n ω)
    (a : ℕ → ℝ) (ha : a =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 - γ)))
    (hA : ∀ n ω, 0 ≤ A n ω ∧ A n ω ≤ a n) (hAi : ∀ n, Integrable (A n) μ)
    (hB2 : ∀ n, MemLp (B n) 2 μ) (hEB : ∀ n, phi γ n (Cbar n) = a n + μ[B n])
    (hVB : ∀ n, variance (B n) μ ≤ μ[B n])
    (hRi : ∀ n, Integrable (R n) μ)
    (imax ED EY EDw : ℕ → ℝ)
    (hR : ∀ n, ∫ ω, |R n ω| ∂μ ≤ ED n + EY n) (hY : ∀ n, EY n ≤ EDw n)
    (himax : imax =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)))
    (hED : ED =O[atTop] (fun n => √(imax n)))
    (hEDw : EDw =O[atTop] (fun n => √(Ssum γ n * imax n)))
    (ECw : ℕ → ℝ) (hECw : ECw ~[atTop] (fun n => Wt γ n (Cbar n))) :
    (fun n => μ[Hs n]) ~[atTop] (fun n => Wt γ n (Cbar n)) ∧
      (fun n => μ[Hs n]) ~[atTop] ECw ∧
      TendstoInMeasure μ (fun n ω => Hs n ω / μ[Hs n]) atTop (fun _ => 1) := by
  have hγ1 : 1 < γ := by linarith
  set Wc : ℕ → ℝ := fun n => Wt γ n (Cbar n) with hWc
  have hWpos : ∀ᶠ n in atTop, 0 < Wc n := by
    filter_upwards [hCne] with n hn using W_pos hγ1 hn
  have hO := npow_isBigO_W h2 hW
  -- the term `A`: `h_n - i_max = O(n^(3-γ)) = o(W(C̄_n))`
  have ha_o : a =o[atTop] Wc :=
    ha.trans_isLittleO ((npow_isLittleO (halo_size_termA_exponent h2).1).trans_isBigO hO)
  have hEA : (fun n => μ[A n]) =o[atTop] Wc := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) ha_o
    have h1 : ‖∫ ω, A n ω ∂μ‖ ≤ a n * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hA n ω).1]; exact (hA n ω).2)
    rw [probReal_univ, mul_one] at h1
    rw [one_mul]; exact le_trans h1 (le_abs_self _)
  -- the term `R`: `E|R| = O(n^((5-γ)/4)) = o(W(C̄_n))`
  obtain ⟨hEDo, hEDwo⟩ := Dn_isBigO h2 himax hED hEDw
  have hRo : (fun n => ∫ ω, |R n ω| ∂μ) =o[atTop] Wc := by
    have h1 := integral_isBigO_of_le (μ := μ) (R := R) (u := fun n => ED n + EDw n)
      fun n => by linarith [hR n, hY n]
    exact (h1.trans (hEDo.add hEDwo)).trans_isLittleO
      ((npow_isLittleO (by linarith [(halo_size_termR_exponent h3).2,
        (halo_size_termR_exponent h3).1])).trans_isBigO hO)
  have hER : (fun n => μ[R n]) =o[atTop] Wc := (integral_isBigO_integral_abs R).trans_isLittleO hRo
  -- the term `B`: `E[B] = φ(C̄_n) - (h_n - i_max) ∼ W(C̄_n)`
  have hEBe : (fun n => μ[B n]) ~[atTop] Wc := by
    have := (maincliquehalo h2 h3 Cbar hCne hW).sub_isLittleO ha_o
    refine this.congr_left (Eventually.of_forall fun n => ?_)
    simp only [Pi.sub_apply, hEB n]; ring
  -- expectation of `|∂C_n|`
  have hEH : (fun n => μ[Hs n]) ~[atTop] Wc := by
    have h1 := (hEA.add_isEquivalent hEBe).add_isLittleO hER
    refine h1.congr_left (Eventually.of_forall fun n => ?_)
    have hBi : Integrable (B n) μ := (hB2 n).integrable one_le_two
    have e1 := integral_add (μ := μ) ((hAi n).add hBi) (hRi n)
    have e2 := integral_add (μ := μ) (hAi n) hBi
    show μ[A n] + μ[B n] + μ[R n] = μ[Hs n]
    rw [show Hs n = fun ω => A n ω + B n ω + R n ω from funext (hdec n)]
    simp only [Pi.add_apply] at e1 e2 ⊢
    rw [e1, e2]
  refine ⟨hEH, hEH.trans hECw.symm, ?_⟩
  -- law of large numbers
  have hEBpos := hEBe.eventually_pos hWpos
  have hEBtop : Tendsto (fun n => μ[B n]) atTop atTop :=
    hEBe.symm.tendsto_atTop (W_tendsto_atTop h2 h3 hW)
  have hvar : Tendsto (fun n => variance (B n) μ / (μ[B n]) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hEBtop) (Eventually.of_forall fun n => by
        have := variance_nonneg (B n) μ; positivity) ?_
    filter_upwards [hEBpos] with n hn
    rw [Function.comp_apply, div_le_iff₀ (by positivity)]
    calc variance (B n) μ ≤ μ[B n] := hVB n
      _ = (μ[B n])⁻¹ * (μ[B n]) ^ 2 := by field_simp
  have hBc := tendstoInMeasure_div_of_equiv
    (tendstoInMeasure_div_mean hB2 (hEBpos.mono fun n h => h.ne') hvar) hWpos hEBe
  have hAc := tendstoInMeasure_zero_of_bound (μ := μ) (A := A)
    (fun n ω => by rw [abs_of_nonneg (hA n ω).1]; exact (hA n ω).2) hWpos ha_o
  have hU := TendstoInMeasure_add_const hAc hBc
  rw [zero_add] at hU
  have hU' : TendstoInMeasure μ (fun n ω => (A n ω + B n ω) / Wc n) atTop (fun _ => 1) :=
    hU.congr_left fun n => ae_of_all _ fun ω => by simp only [add_div]
  exact lln_of_parts (U := fun n ω => A n ω + B n ω) hdec hWpos hU'
    (tendstoInMeasure_zero_of_integral_abs hRi hWpos hRo) hEH

/-- **Theorem `thm:central-halo-weight`** (asymptotic combination of its
proof). Notation: `HW n = W(∂C_n) = Wb n + Rw n` with `Wb n = W(∂C̄_n)`
and `Rw n = R^(w)`; `whn n = w_{h_n+1}`; `EDw`, `EYw` stand for
`E[∑_{j∈D_n} w_j]`, `E[Y^(w)_n]`; `T n = (1/S) ∑_{i>h_n} w_i²`.
Hypotheses (model-specific): `W(C̄_n) ∼ S^((4-γ)/2)` (Lemma `lemma:W`);
`E[W(∂C̄_n)] = H(C̄_n)`; `Var(W(∂C̄_n)) ≤ w_{h_n+1} E[W(∂C̄_n)]` with
`w_{h_n+1} = O(n^((γ-2)/(γ-1)))`; `E|R^(w)| ≤ E[∑_{D_n} w] + E[Y^(w)]`
(`eq:Rw-bound`); `E[Y^(w)] ≤ T · E[∑_{D_n} w]` (union bound and
`eq:greedy-independence`); `T = O(n^((3-γ)(γ-2)/(γ-1)))`;
`i_max = O(n^((3-γ)/2))` and `eq:Dn-weight`.
Conclusions: `E[W(∂C_n)] ∼ Γ(3-γ) ((γ-1)/(γ-2))^(1-(γ-2)²/2) n^(1-(γ-2)²/2)`,
`E[W(∂C_n)] ∼ Γ(3-γ) S (W(C̄_n)/S)^(γ-2)`, and
`W(∂C_n)/E[W(∂C_n)] → 1` in probability. -/
theorem central_halo_weight (h2 : 2 < γ) (h3 : γ < 3)
    (Cbar : ∀ n : ℕ, Finset (Fin n)) (hCne : ∀ᶠ n in atTop, (Cbar n).Nonempty)
    (hW : (fun n => Wt γ n (Cbar n)) ~[atTop] (fun n => Ssum γ n ^ ((4 - γ) / 2)))
    (HW Wb Rw : ℕ → Ω → ℝ) (hdec : ∀ n ω, HW n ω = Wb n ω + Rw n ω)
    (hWb2 : ∀ n, MemLp (Wb n) 2 μ) (hEWb : ∀ n, μ[Wb n] = Hw γ n (Cbar n))
    (whn : ℕ → ℝ) (hVWb : ∀ n, variance (Wb n) μ ≤ whn n * μ[Wb n])
    (hwhn : whn =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((γ - 2) / (γ - 1))))
    (hRwi : ∀ n, Integrable (Rw n) μ)
    (imax EDw EYw T : ℕ → ℝ)
    (hRw : ∀ n, ∫ ω, |Rw n ω| ∂μ ≤ EDw n + EYw n) (hYw : ∀ n, EYw n ≤ T n * EDw n)
    (hT : T =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) * (γ - 2) / (γ - 1))))
    (himax : imax =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((3 - γ) / 2)))
    (hEDw : EDw =O[atTop] (fun n => √(Ssum γ n * imax n))) :
    (fun n => μ[HW n]) ~[atTop]
        (fun n : ℕ => Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2)
          * (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) ∧
      (fun n => μ[HW n]) ~[atTop] (fun n => Mval γ n (Cbar n)) ∧
      TendstoInMeasure μ (fun n ω => HW n ω / μ[HW n]) atTop (fun _ => 1) := by
  set e := 1 - (γ - 2) ^ 2 / 2 with he
  set M : ℕ → ℝ := fun n => Mval γ n (Cbar n) with hM
  obtain ⟨hHM, hMc⟩ := certified_halo_weight h2 h3 Cbar hCne hW
  have hMpos : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [eventually_ge_atTop 1, hCne] with n hn hCn using Mval_pos h2 h3 hn hCn
  have hCpos : 0 < Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ e :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
  have hO : (fun n : ℕ => (n : ℝ) ^ e) =O[atTop] M := npow_isBigO_of_equiv hCpos hMc
  -- expectation of `W(∂C̄_n)`
  have hEWbM : (fun n => μ[Wb n]) ~[atTop] M :=
    hHM.congr_left (Eventually.of_forall fun n => (hEWb n).symm)
  -- the correction `R^(w)`: `E|R^(w)| = o(M)`
  obtain ⟨-, hEDwo⟩ := Dn_isBigO h2 himax (ED := fun n => √(imax n)) (isBigO_refl _ _) hEDw
  obtain ⟨hs1, hs2⟩ := central_halo_size_exponent h2 h3
  obtain ⟨hw1, hw2⟩ := central_halo_weight_exponent h2 h3
  have hRwo : (fun n => ∫ ω, |Rw n ω| ∂μ) =o[atTop] M := by
    have h1 := integral_isBigO_of_le (μ := μ) (R := Rw) (u := fun n => EDw n + T n * EDw n)
      fun n => by linarith [hRw n, hYw n]
    have hD : EDw =o[atTop] M :=
      hEDwo.trans_isLittleO ((npow_isLittleO (by linarith)).trans_isBigO hO)
    have hTD : (fun n => T n * EDw n) =o[atTop] M :=
      (npow_mul_isBigO hT hEDwo).trans_isLittleO
        ((npow_isLittleO (by linarith)).trans_isBigO hO)
    exact h1.trans_isLittleO (hD.add hTD)
  have hERw : (fun n => μ[Rw n]) =o[atTop] M :=
    (integral_isBigO_integral_abs Rw).trans_isLittleO hRwo
  -- expectation of `W(∂C_n)`
  have hEH : (fun n => μ[HW n]) ~[atTop] M := by
    refine (hEWbM.add_isLittleO hERw).congr_left (Eventually.of_forall fun n => ?_)
    simp only [Pi.add_apply]
    rw [show HW n = fun ω => Wb n ω + Rw n ω from funext (hdec n),
      integral_add ((hWb2 n).integrable one_le_two) (hRwi n)]
  refine ⟨hEH.trans hMc, hEH, ?_⟩
  -- Chebyshev for `W(∂C̄_n)`: `Var/E² ≤ w_{h_n+1}/E → 0`
  have hEWbpos := hEWbM.eventually_pos hMpos
  obtain ⟨hv1, hv2⟩ := certified_halo_weight_var_exponent h2 h3
  have hwo : whn =o[atTop] (fun n => μ[Wb n]) :=
    hwhn.trans_isLittleO (((npow_isLittleO (by linarith)).trans_isBigO hO).trans_isBigO
      hEWbM.isBigO_symm)
  have hvar : Tendsto (fun n => variance (Wb n) μ / (μ[Wb n]) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hwo.tendsto_div_nhds_zero (Eventually.of_forall fun n => by
        have := variance_nonneg (Wb n) μ; positivity) ?_
    filter_upwards [hEWbpos] with n hn
    rw [div_le_iff₀ (by positivity)]
    calc variance (Wb n) μ ≤ whn n * μ[Wb n] := hVWb n
      _ = whn n / μ[Wb n] * (μ[Wb n]) ^ 2 := by field_simp
  have hWbM := tendstoInMeasure_div_of_equiv
    (tendstoInMeasure_div_mean hWb2 (hEWbpos.mono fun n h => h.ne') hvar) hMpos hEWbM
  exact lln_of_parts hdec hMpos hWbM (tendstoInMeasure_zero_of_integral_abs hRwi hMpos hRwo) hEH

end central

end AsymHalo

end ChungLuShells
