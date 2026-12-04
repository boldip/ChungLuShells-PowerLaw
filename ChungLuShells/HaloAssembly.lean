/-
  Assembly of the deterministic content of Lemma `lemma:whalo`,
  Lemma `lemma:whaloweight` (the two-sided bound on `H(X)` quoted in the
  proof of Lemma `lemma:uniform`) and Lemma `lemma:uniform`, from the
  steps proved in `HaloSteps`, `Sandwich`, `GammaIntegral`, `CliqueSteps`
  and `UniformShells`.

  Setting: `n ≥ 1`, vertices `Fin n` (index `i` is vertex `i+1` of the
  paper), `γ ∈ (2,3)`, `ρ = 1/(γ-1)`, `w_i = (n/i)^ρ`, `S = ∑ w_i`,
  `p_{uv} = min (w_u w_v / S) 1`, `X` a nonempty set of vertices,
  `W = ∑_{x∈X} w_x`, and the deterministic quantities
  `φ(X) = ∑_{v∉X} (1 - ∏_{u∈X} (1 - p_{uv}))`,
  `H(X) = ∑_{v∉X} w_v (1 - ∏_{u∈X} (1 - p_{uv}))`.
  In the paper `φ(X) = E|∂X|` and `H(X) = E[W(∂X)]` by independence of the
  edges; that probabilistic identity is not formalized here.
-/
import Mathlib
import ChungLuShells.Sandwich
import ChungLuShells.GammaIntegral
import ChungLuShells.HaloSteps
import ChungLuShells.CliqueSteps
import ChungLuShells.UniformShells

open Real MeasureTheory Set Finset

namespace ChungLuShells

namespace HaloAssembly

open HaloSteps

set_option linter.unusedSectionVars false

/-! ### The model -/

/-- The weight `w_{i+1} = (n/(i+1))^(1/(γ-1))` of the vertex of index `i : Fin n`. -/
noncomputable def wt (γ : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  ((n : ℝ) / ((i : ℕ) + 1 : ℝ)) ^ (1 / (γ - 1))

/-- `S = ∑_i w_i`. -/
noncomputable def Ssum (γ : ℝ) (n : ℕ) : ℝ := ∑ i, wt γ n i

/-- `w_max = n^(1/(γ-1))`. -/
noncomputable def wmax (γ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 / (γ - 1))

/-- The edge probability `p_{uv} = min (w_u w_v / S, 1)`. -/
noncomputable def pr (γ : ℝ) (n : ℕ) (u v : Fin n) : ℝ :=
  min (wt γ n u * wt γ n v / Ssum γ n) 1

/-- `W(X) = ∑_{x∈X} w_x`. -/
noncomputable def Wt (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) : ℝ := ∑ x ∈ X, wt γ n x

/-- `φ(X) = ∑_{v∉X} (1 - ∏_{u∈X} (1 - p_{uv}))` (`= E|∂X|` in the paper). -/
noncomputable def phi (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) : ℝ :=
  ∑ v ∈ Xᶜ, (1 - ∏ u ∈ X, (1 - pr γ n u v))

/-- `H(X) = ∑_{v∉X} w_v (1 - ∏_{u∈X} (1 - p_{uv}))` (`= E[W(∂X)]` in the paper). -/
noncomputable def Hw (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) : ℝ :=
  ∑ v ∈ Xᶜ, wt γ n v * (1 - ∏ u ∈ X, (1 - pr γ n u v))

/-- `w* = max_{x∈X} w_x` (for nonempty `X`). -/
noncomputable def wstar (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) (hX : X.Nonempty) : ℝ :=
  X.sup' hX (wt γ n)

/-- `M(X) = Γ(3-γ) S (W/S)^(γ-2)`. -/
noncomputable def Mval (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) : ℝ :=
  Real.Gamma (3 - γ) * Ssum γ n * (Wt γ n X / Ssum γ n) ^ (γ - 2)

/-- The truncated Gamma integral `J = ∫_{W/S}^{w_max W/S} s^(1-γ)(1-e^(-s)) ds`
of Step 4 of the proof of Lemma `lemma:whaloweight`. -/
noncomputable def Jint (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) : ℝ :=
  ∫ s in (Wt γ n X / Ssum γ n)..(wmax γ n * (Wt γ n X / Ssum γ n)),
    s ^ (1 - γ) * (1 - exp (-s))

/-- The constant `K₁ = (γ-1)(1/(4-γ) + 1/(γ-2))` of Step 5 of the proof of
Lemma `lemma:whaloweight`. -/
noncomputable def K1 (γ : ℝ) : ℝ := (γ - 1) * (1 / (4 - γ) + 1 / (γ - 2))

/-! ### Elementary facts on the weights -/

section basics

variable {γ : ℝ} {n : ℕ}

theorem wt_ge_one (hγ : 1 < γ) (i : Fin n) : 1 ≤ wt γ n i := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by
    have := i.isLt; exact_mod_cast Nat.succ_le_of_lt this
  exact one_le_weight hγ (by positivity) hi

theorem wt_pos (hγ : 1 < γ) (i : Fin n) : 0 < wt γ n i :=
  lt_of_lt_of_le zero_lt_one (wt_ge_one hγ i)

theorem wt_le_wmax (hγ : 1 < γ) (i : Fin n) : wt γ n i ≤ wmax γ n := by
  have hρ : 0 ≤ 1 / (γ - 1) := by have : 0 < γ - 1 := by linarith
                                  positivity
  unfold wt wmax
  refine Real.rpow_le_rpow (by positivity) ?_ hρ
  exact div_le_self (Nat.cast_nonneg n) (by linarith [((i : ℕ).cast_nonneg : (0 : ℝ) ≤ (i : ℕ))])

/-- `S ≥ n`, because every weight is at least `1`. -/
theorem n_le_S (hγ : 1 < γ) : (n : ℝ) ≤ Ssum γ n := by
  have := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => wt_ge_one hγ i
  simpa [Ssum] using this

theorem S_pos (hγ : 1 < γ) (hn : 1 ≤ n) : 0 < Ssum γ n :=
  lt_of_lt_of_le (by exact_mod_cast hn) (n_le_S hγ)

theorem W_pos (hγ : 1 < γ) {X : Finset (Fin n)} (hX : X.Nonempty) : 0 < Wt γ n X :=
  Finset.sum_pos (fun i _ => wt_pos hγ i) hX

theorem W_le_S (hγ : 1 < γ) (X : Finset (Fin n)) : Wt γ n X ≤ Ssum γ n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => (wt_pos hγ i).le)

/-- Sums over the vertices are sums over `range n` of the weight function. -/
theorem sum_wt_eq (F : ℝ → ℝ) :
    ∑ i : Fin n, F (wt γ n i)
      = ∑ i ∈ range n, F (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))) :=
  Fin.sum_univ_eq_sum_range (fun i => F (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1)))) n

end basics

/-! ### Step 2 of Lemma `lemma:whalo`: the per-vertex bounds -/

/-- Union bound, deterministic form: for `p_u ∈ [0,1]`,
`1 - ∏_{u∈s} (1 - p_u) ≤ ∑_{u∈s} p_u`. -/
theorem one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι)
    (h0 : ∀ u ∈ s, 0 ≤ p u) (h1 : ∀ u ∈ s, p u ≤ 1) :
    1 - ∏ u ∈ s, (1 - p u) ≤ ∑ u ∈ s, p u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun u hu => h0 u (mem_insert_of_mem hu))
      (fun u hu => h1 u (mem_insert_of_mem hu))
    have hQ0 : 0 ≤ ∏ u ∈ s, (1 - p u) :=
      Finset.prod_nonneg fun u hu => by linarith [h1 u (mem_insert_of_mem hu)]
    have hQ1 : ∏ u ∈ s, (1 - p u) ≤ 1 :=
      Finset.prod_le_one₀ (fun u hu => by linarith [h1 u (mem_insert_of_mem hu)])
        (fun u hu => by linarith [h0 u (mem_insert_of_mem hu)])
    have ha0 := h0 a (mem_insert_self a s)
    nlinarith

section pervertex

variable {γ : ℝ} {n : ℕ}

theorem pr_nonneg (hγ : 1 < γ) (hn : 1 ≤ n) (u v : Fin n) : 0 ≤ pr γ n u v :=
  le_min (div_nonneg (mul_nonneg (wt_pos hγ u).le (wt_pos hγ v).le) (S_pos hγ hn).le)
    zero_le_one

theorem pr_le_one (u v : Fin n) : pr γ n u v ≤ 1 := min_le_right _ _

theorem prod_nonneg' (X : Finset (Fin n)) (v : Fin n) :
    0 ≤ ∏ u ∈ X, (1 - pr γ n u v) :=
  Finset.prod_nonneg fun u _ => by linarith [pr_le_one (γ := γ) u v]

/-- Lemma `lemma:whalo`, Steps 1-2, upper half of the per-vertex bound:
`1 - ∏_{u∈X} (1 - p_{uv}) ≤ x_v = w_v W / S` (union bound and
`p_{uv} ≤ w_u w_v/S`). -/
theorem pervertex_upper (hγ : 1 < γ) (hn : 1 ≤ n) (X : Finset (Fin n)) (v : Fin n) :
    1 - ∏ u ∈ X, (1 - pr γ n u v) ≤ wt γ n v * Wt γ n X / Ssum γ n := by
  refine le_trans (one_sub_prod_le_sum _ X (fun u _ => pr_nonneg hγ hn u v)
    (fun u _ => pr_le_one u v)) ?_
  calc ∑ u ∈ X, pr γ n u v ≤ ∑ u ∈ X, wt γ n u * wt γ n v / Ssum γ n :=
        Finset.sum_le_sum fun u _ => min_le_left _ _
    _ = wt γ n v * Wt γ n X / Ssum γ n := by
        rw [Wt, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun u _ => by ring

/-- Lemma `lemma:whalo`, Step 2 (Cases A and B), lower half of the per-vertex
bound: `1 - e^(-x_v) ≤ 1 - ∏_{u∈X} (1 - p_{uv})`. -/
theorem pervertex_lower (hγ : 1 < γ) (hn : 1 ≤ n) (X : Finset (Fin n)) (v : Fin n) :
    1 - exp (-(wt γ n v * Wt γ n X / Ssum γ n)) ≤ 1 - ∏ u ∈ X, (1 - pr γ n u v) := by
  by_cases hA : ∃ u ∈ X, pr γ n u v = 1
  · -- Case A: a guaranteed edge
    obtain ⟨u, hu, h1⟩ := hA
    rw [Finset.prod_eq_zero hu (by rw [h1]; ring)]
    linarith [exp_pos (-(wt γ n v * Wt γ n X / Ssum γ n))]
  · -- Case B: the cap is never active
    push Not at hA
    have hS := S_pos hγ hn
    have heq : ∀ u ∈ X, pr γ n u v = wt γ n u * wt γ n v / Ssum γ n := by
      intro u hu
      have hlt : pr γ n u v < 1 := lt_of_le_of_ne (pr_le_one u v) (hA u hu)
      unfold pr at hlt ⊢
      rcases min_lt_iff.mp hlt with h | h
      · exact min_eq_left h.le
      · exact absurd h (lt_irrefl _)
    rw [Finset.prod_congr rfl fun u hu => by rw [heq u hu]]
    have hle := whalo_step2_prod_le (fun u => wt γ n u * wt γ n v / Ssum γ n) X
      (fun u _ => div_nonneg (mul_nonneg (wt_pos hγ u).le (wt_pos hγ v).le) hS.le)
      (fun u hu => by rw [← heq u hu]; exact pr_le_one u v)
    have hsum : ∑ u ∈ X, wt γ n u * wt γ n v / Ssum γ n = wt γ n v * Wt γ n X / Ssum γ n := by
      rw [Wt, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [hsum] at hle
    linarith

end pervertex

/-! ### Step 5 of Lemma `lemma:whalo`: light and heavy vertices -/

/-- Lemma `lemma:whalo`, Step 5: with `a = W/S > 0`, `T = 1/a = S/W` and any
upper limit `b ≥ 1`,
`∫_1^b h(a y) y^(-γ) dy ≤ a^(γ-1)/(2(3-γ)) + a^(γ-1)/(γ-2)`,
using `h(x) ≤ x²/2` below `T` (light) and `h(x) ≤ x` above `T` (heavy).
As in the paper, the light integral is bounded by its upper boundary term
(here: the domain is enlarged to `(0,∞)`, which covers the case `T = 1`). -/
theorem whalo_step5_integral {γ a b : ℝ} (h2 : 2 < γ) (h3 : γ < 3) (ha : 0 < a)
    (hb : 1 ≤ b) :
    ∫ y in (1 : ℝ)..b, hfun (a * y) * y ^ (-γ)
      ≤ a ^ (γ - 1) / (2 * (3 - γ)) + a ^ (γ - 1) / (γ - 2) := by
  set T := a⁻¹ with hT
  have hT0 : 0 < T := inv_pos.mpr ha
  set φ : ℝ → ℝ := fun y => hfun (a * y) * y ^ (-γ) with hφ
  have hmeas : Measurable φ := by
    simp only [hφ, hfun]
    exact ((measurable_const.mul measurable_id).min
      (((measurable_const.mul measurable_id).pow_const 2).div_const 2)).mul
      (measurable_id.pow_const _)
  have hφ0 : ∀ y, 0 < y → 0 ≤ φ y := fun y hy => by
    simp only [hφ, hfun]
    exact mul_nonneg (le_min (by positivity) (by positivity)) (Real.rpow_nonneg hy.le _)
  have hb1 : ∀ y, 0 < y → φ y ≤ a ^ 2 / 2 * y ^ (2 - γ) := by
    intro y hy
    calc φ y ≤ (a * y) ^ 2 / 2 * y ^ (-γ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.le _)
      _ = a ^ 2 / 2 * (y ^ (2 : ℝ) * y ^ (-γ)) := by rw [Real.rpow_two]; ring
      _ = a ^ 2 / 2 * y ^ (2 - γ) := by
          rw [← Real.rpow_add hy]; ring_nf
  have hb2 : ∀ y, 0 < y → φ y ≤ a * y ^ (1 - γ) := by
    intro y hy
    calc φ y ≤ (a * y) * y ^ (-γ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy.le _)
      _ = a * (y ^ (-γ) * y) := by ring
      _ = a * y ^ (1 - γ) := by
          rw [← Real.rpow_add_one hy.ne']; congr 2; ring
  have hg1 : IntervalIntegrable (fun y : ℝ => a ^ 2 / 2 * y ^ (2 - γ)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hg2 : IntegrableOn (fun y : ℝ => a * y ^ (1 - γ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hT0).const_mul a
  have hint1 : IntegrableOn φ (Ioc 0 T) := by
    have hg1' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).mp hg1
    refine Integrable.mono hg1' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := hy.1
    rw [Real.norm_of_nonneg (hφ0 y hy'),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hy'.le _))]
    exact hb1 y hy'
  have hint2 : IntegrableOn φ (Ioi T) := by
    refine Integrable.mono hg2 hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := lt_trans hT0 hy
    rw [Real.norm_of_nonneg (hφ0 y hy'),
      Real.norm_of_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hy'.le _))]
    exact hb2 y hy'
  have hint1' : IntervalIntegrable φ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).mpr hint1
  have hint0 : IntegrableOn φ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT0.le]
    exact hint1.union hint2
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hint1' hint2
  -- algebra of `T = 1/a`
  have hTpow : ∀ x : ℝ, T ^ x = a ^ (-x) := fun x => by
    rw [hT, Real.inv_rpow ha.le, Real.rpow_neg ha.le]
  have hI1 : ∫ y in (0 : ℝ)..T, φ y ≤ a ^ (γ - 1) / (2 * (3 - γ)) := by
    calc ∫ y in (0 : ℝ)..T, φ y ≤ ∫ y in (0 : ℝ)..T, a ^ 2 / 2 * y ^ (2 - γ) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hT0.le hint1' hg1
            fun y hy => hb1 y hy.1
      _ = a ^ 2 / 2 * (T ^ (3 - γ) / (3 - γ)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - γ)),
            show (2 : ℝ) - γ + 1 = 3 - γ by ring, Real.zero_rpow (by linarith), sub_zero]
      _ = a ^ (γ - 1) / (2 * (3 - γ)) := by
          rw [hTpow, ← Real.rpow_two, mul_div_assoc', div_mul_eq_mul_div,
            ← Real.rpow_add ha, show (2 : ℝ) + -(3 - γ) = γ - 1 by ring]
          field_simp
  have hI2 : ∫ y in Ioi T, φ y ≤ a ^ (γ - 1) / (γ - 2) := by
    calc ∫ y in Ioi T, φ y ≤ ∫ y in Ioi T, a * y ^ (1 - γ) :=
          setIntegral_mono_on hint2 hg2 measurableSet_Ioi fun y hy => hb2 y (lt_trans hT0 hy)
      _ = a * (T ^ (2 - γ) / (γ - 2)) := by
          rw [integral_const_mul, heavy_integral_eq h2 hT0]
      _ = a ^ (γ - 1) / (γ - 2) := by
          rw [hTpow, mul_div_assoc', ← Real.rpow_one_add' ha.le (by linarith)]
          congr 2; ring
  have hmono : ∫ y in (1 : ℝ)..b, φ y ≤ ∫ y in Ioi 0, φ y := by
    rw [intervalIntegral.integral_of_le hb]
    refine setIntegral_mono_set hint0 ?_
      (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)).eventuallyLE
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => hφ0 y hy)
  calc ∫ y in (1 : ℝ)..b, φ y ≤ ∫ y in Ioi 0, φ y := hmono
    _ = (∫ y in (0 : ℝ)..T, φ y) + ∫ y in Ioi T, φ y := hsplit.symm
    _ ≤ _ := add_le_add hI1 hI2

section whalo

variable {γ : ℝ} {n : ℕ}

/-- Lemma `lemma:whalo`, inequality `(G)` (Steps 4-5):
`G = ∑_{i=1}^n g(x_i) ≤ w_max W/S + C_γ W (W/S)^(γ-2)`. -/
theorem whalo_G_bound (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) {X : Finset (Fin n)}
    (hX : X.Nonempty) :
    ∑ i, gfun (wt γ n i * Wt γ n X / Ssum γ n)
      ≤ wmax γ n * Wt γ n X / Ssum γ n
        + Cγ γ * Wt γ n X * (Wt γ n X / Ssum γ n) ^ (γ - 2) := by
  have hγ1 : 1 < γ := by linarith
  have hS := S_pos hγ1 hn
  have hW := W_pos hγ1 hX
  set W := Wt γ n X
  set S := Ssum γ n
  set a := W / S with ha_def
  have ha : 0 < a := div_pos hW hS
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : 0 ≤ 1 / (γ - 1) := by have : 0 < γ - 1 := by linarith
                                  positivity
  have hwm : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (γ - 1)) := Real.one_le_rpow hn1 hρ
  have h4 := whalo_step4 hγ1 ha.le hn
  have hconv : ∑ i, gfun (wt γ n i * W / S)
      = ∑ i ∈ range n, gfun (a * ((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))) := by
    rw [← sum_wt_eq (fun y => gfun (a * y))]
    exact Finset.sum_congr rfl fun i _ => by rw [ha_def]; ring_nf
  have h5 := whalo_step5_integral h2 h3 ha hwm
  have hcoef : 0 ≤ (γ - 1) * (n : ℝ) := by have : 0 < γ - 1 := by linarith
                                           positivity
  have h5' := mul_le_mul_of_nonneg_left h5 hcoef
  have hC : (γ - 1) * (n : ℝ) * (a ^ (γ - 1) / (2 * (3 - γ)) + a ^ (γ - 1) / (γ - 2))
      = Cγ γ * ((n : ℝ) * a ^ (γ - 1)) := by
    rw [← Cγ_combine]; ring
  have hnS : (n : ℝ) * a ^ (γ - 1) ≤ S * a ^ (γ - 1) :=
    mul_le_mul_of_nonneg_right (n_le_S hγ1) (Real.rpow_nonneg ha.le _)
  have hfin : S * a ^ (γ - 1) = W * a ^ (γ - 2) := final_rewrite γ hW hS
  have hCpos := (Cγ_pos h2 h3).le
  have h6 : Cγ γ * ((n : ℝ) * a ^ (γ - 1)) ≤ Cγ γ * W * a ^ (γ - 2) := by
    rw [mul_assoc, ← hfin]; exact mul_le_mul_of_nonneg_left hnS hCpos
  have h7 : a * (n : ℝ) ^ (1 / (γ - 1)) = wmax γ n * W / S := by
    rw [ha_def, wmax]; ring
  rw [hconv]
  linarith

/-- **Lemma `lemma:whalo`** (deterministic form): for `γ ∈ (2,3)`, every
`n ≥ 1` and every nonempty set `X` of vertices, with `W = W(X)`,
`W (1 - W/S - w_max/S - C_γ (W/S)^(γ-2)) ≤ φ(X) ≤ W (1 - W/S)`,
where `φ(X) = ∑_{v∉X} (1 - ∏_{u∈X} (1 - p_{uv}))` (`= E|∂X|`) and
`C_γ = (γ-1)(1/(γ-2) + 1/(2(3-γ)))`. -/
theorem whalo (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) {X : Finset (Fin n)}
    (hX : X.Nonempty) :
    Wt γ n X * (1 - Wt γ n X / Ssum γ n - wmax γ n / Ssum γ n
        - Cγ γ * (Wt γ n X / Ssum γ n) ^ (γ - 2)) ≤ phi γ n X ∧
      phi γ n X ≤ Wt γ n X * (1 - Wt γ n X / Ssum γ n) := by
  have hγ1 : 1 < γ := by linarith
  have hS := S_pos hγ1 hn
  constructor
  · have hG := whalo_G_bound h2 h3 hn hX
    have hlow : ∑ v ∈ Xᶜ, (1 - exp (-(wt γ n v * Wt γ n X / Ssum γ n))) ≤ phi γ n X :=
      Finset.sum_le_sum fun v _ => pervertex_lower hγ1 hn X v
    have h3' := whalo_step3_le (fun v => wt γ n v * Wt γ n X / Ssum γ n) X
    have hx : ∑ v ∈ Xᶜ, wt γ n v * Wt γ n X / Ssum γ n
        = Wt γ n X * (1 - Wt γ n X / Ssum γ n) := by
      rw [← whalo_step1_rewrite hS.ne']
      have := whalo_step1_sum (wt γ n) X
      simp only [Wt, Ssum] at this ⊢
      rw [← this]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hx] at h3'
    have : Wt γ n X * (1 - Wt γ n X / Ssum γ n - wmax γ n / Ssum γ n
        - Cγ γ * (Wt γ n X / Ssum γ n) ^ (γ - 2))
        = Wt γ n X * (1 - Wt γ n X / Ssum γ n) - (wmax γ n * Wt γ n X / Ssum γ n
          + Cγ γ * Wt γ n X * (Wt γ n X / Ssum γ n) ^ (γ - 2)) := by ring
    linarith
  · exact whalo_step1_upper (wt γ n) (fun v => 1 - ∏ u ∈ X, (1 - pr γ n u v)) X hS.ne'
      fun v _ => pervertex_upper hγ1 hn X v

end whalo

/-! ### Lemma `lemma:whaloweight`: the two-sided bound on `H(X)` -/

theorem y_mul_rpow_neg {y γ : ℝ} (hy : 0 < y) : y * y ^ (-γ) = y ^ (1 - γ) := by
  rw [mul_comm, ← Real.rpow_add_one hy.ne']; ring_nf

theorem pos_of_mem_uIcc {y b : ℝ} (hb : 1 ≤ b) (hy : y ∈ uIcc 1 b) : 0 < y := by
  rw [uIcc_of_le hb] at hy; linarith [hy.1]

section whaloweight

variable {γ : ℝ} {n : ℕ}

theorem one_le_wmax (hγ : 1 < γ) (hn : 1 ≤ n) : 1 ≤ wmax γ n := by
  have : 0 < γ - 1 := by linarith
  exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

/-- Lemma `lemma:whaloweight`, Step 3 (with the change of variables), for the
weights of the model: for `F` nonnegative and nondecreasing on `[1,∞)`,
`(γ-1) n ∫_1^{w_max} F(y) y^(-γ) dy ≤ ∑_i F(w_i)
  ≤ F(w_max) + (γ-1) n ∫_1^{w_max} F(y) y^(-γ) dy`. -/
theorem sum_F_bounds (hγ : 1 < γ) (hn : 1 ≤ n) {F : ℝ → ℝ}
    (hF0 : ∀ y, 1 ≤ y → 0 ≤ F y) (hFm : MonotoneOn F (Ici 1)) :
    (γ - 1) * n * (∫ y in (1 : ℝ)..wmax γ n, F y * y ^ (-γ)) ≤ ∑ i, F (wt γ n i) ∧
      ∑ i, F (wt γ n i) ≤ F (wmax γ n) + (γ - 1) * n * ∫ y in (1 : ℝ)..wmax γ n, F y * y ^ (-γ) := by
  rw [sum_wt_eq]
  exact whaloweight_step3_subst hγ hn hF0 hFm

/-- Lemma `lemma:whaloweight`, Step 4: with `L = ∑_i w_i (1 - e^(-x_i))`,
`(γ-1) n (W/S)^(γ-2) J ≤ L ≤ w_max + (γ-1) n (W/S)^(γ-2) J`
(`I = (W/S)^(γ-2) J`). -/
theorem whaloweight_L_bounds (h2 : 2 < γ) (hn : 1 ≤ n) {X : Finset (Fin n)}
    (hX : X.Nonempty) :
    (γ - 1) * n * (Wt γ n X / Ssum γ n) ^ (γ - 2) * Jint γ n X
        ≤ ∑ i, wt γ n i * (1 - exp (-(wt γ n i * Wt γ n X / Ssum γ n))) ∧
      ∑ i, wt γ n i * (1 - exp (-(wt γ n i * Wt γ n X / Ssum γ n)))
        ≤ wmax γ n + (γ - 1) * n * (Wt γ n X / Ssum γ n) ^ (γ - 2) * Jint γ n X := by
  have hγ1 : 1 < γ := by linarith
  have hS := S_pos hγ1 hn
  have hW := W_pos hγ1 hX
  set a := Wt γ n X / Ssum γ n with ha_def
  have ha : 0 < a := div_pos hW hS
  have hwm := one_le_wmax hγ1 hn
  set F : ℝ → ℝ := fun y => y * (1 - exp (-(y * a))) with hF
  have hF0 : ∀ y, 1 ≤ y → 0 ≤ F y := fun y hy => by
    have : exp (-(y * a)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg (by linarith) (by linarith)
  have hFm : MonotoneOn F (Ici 1) := by
    intro y hy z hz hyz
    have hy' : (1 : ℝ) ≤ y := hy
    have h1 : exp (-(z * a)) ≤ exp (-(y * a)) := exp_le_exp.mpr (by nlinarith)
    have h0 : exp (-(y * a)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_mul hyz (by linarith) (by linarith) (by linarith)
  obtain ⟨hlo, hhi⟩ := sum_F_bounds hγ1 hn hF0 hFm
  have hint : ∫ y in (1 : ℝ)..wmax γ n, F y * y ^ (-γ) = a ^ (γ - 2) * Jint γ n X := by
    rw [Jint, ← ha_def, ← whaloweight_step4_subst ha (by linarith : (0 : ℝ) < wmax γ n)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 := pos_of_mem_uIcc hwm hy
    simp only [hF]
    rw [← y_mul_rpow_neg hy0]; ring
  have hsum : ∑ i, F (wt γ n i) = ∑ i, wt γ n i * (1 - exp (-(wt γ n i * Wt γ n X / Ssum γ n))) :=
    Finset.sum_congr rfl fun i _ => by simp only [hF, ha_def, mul_div_assoc]
  have hFw : F (wmax γ n) ≤ wmax γ n := by
    simp only [hF]
    have : 0 < exp (-(wmax γ n * a)) := exp_pos _
    nlinarith
  rw [hint, hsum] at hlo hhi
  constructor
  · linarith
  · linarith

/-- Lemma `lemma:whaloweight`, Step 5 (`E₁`): with `c = w* W/S² > 0`,
`E₁ = ∑_i w_i min(1, c w_i²) ≤ w_max + K₁ n c^((γ-2)/2)`. -/
theorem whaloweight_E1_bound (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∑ i, wt γ n i * min 1 (c * wt γ n i ^ 2)
      ≤ wmax γ n + K1 γ * n * c ^ ((γ - 2) / 2) := by
  have hγ1 : 1 < γ := by linarith
  have hwm := one_le_wmax hγ1 hn
  set F : ℝ → ℝ := fun y => y * min 1 (c * y ^ 2) with hF
  have hF0 : ∀ y, 1 ≤ y → 0 ≤ F y := fun y hy =>
    mul_nonneg (by linarith) (le_min zero_le_one (by positivity))
  have hFm : MonotoneOn F (Ici 1) := by
    intro y hy z hz hyz
    have hy' : (1 : ℝ) ≤ y := hy
    have : c * y ^ 2 ≤ c * z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hc.le
    exact mul_le_mul hyz (min_le_min le_rfl this) (le_min zero_le_one (by positivity))
      (by linarith)
  obtain ⟨-, hhi⟩ := sum_F_bounds hγ1 hn hF0 hFm
  set φ : ℝ → ℝ := fun y => y ^ (1 - γ) * min 1 (c * y ^ 2) with hφ
  have hcongr : ∫ y in (1 : ℝ)..wmax γ n, F y * y ^ (-γ) = ∫ y in (1 : ℝ)..wmax γ n, φ y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 := pos_of_mem_uIcc hwm hy
    simp only [hF, hφ]
    rw [mul_comm y, mul_assoc, y_mul_rpow_neg hy0, mul_comm]
  have hmeas : Measurable φ := by
    simp only [hφ]
    exact (measurable_id.pow_const _).mul (measurable_const.min
      (measurable_const.mul (measurable_id.pow_const _)))
  have hint : IntegrableOn φ (Ioi 1) := by
    refine Integrable.mono (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - γ < -1) zero_lt_one)
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := lt_trans zero_lt_one hy
    have hm0 : 0 ≤ min 1 (c * y ^ 2) := le_min zero_le_one (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy'.le _) hm0),
      Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)]
    calc y ^ (1 - γ) * min 1 (c * y ^ 2) ≤ y ^ (1 - γ) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hy'.le _)
      _ = y ^ (1 - γ) := mul_one _
  have hmono : ∫ y in (1 : ℝ)..wmax γ n, φ y ≤ ∫ y in Ioi 1, φ y := by
    rw [intervalIntegral.integral_of_le hwm]
    refine setIntegral_mono_set hint ?_ Set.Ioc_subset_Ioi_self.eventuallyLE
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    have hy' : 0 < y := lt_trans zero_lt_one hy
    exact mul_nonneg (Real.rpow_nonneg hy'.le _) (le_min zero_le_one (by positivity))
  have hE := whaloweight_step5_E1_integral h2 h3 hc
  rw [whaloweight_step5_y0_pow hc] at hE
  have hcoef : 0 ≤ (γ - 1) * (n : ℝ) := by have : 0 < γ - 1 := by linarith
                                           positivity
  have hb := mul_le_mul_of_nonneg_left (le_trans hmono hE) hcoef
  have hFw : F (wmax γ n) ≤ wmax γ n := by
    simp only [hF]
    have : min 1 (c * wmax γ n ^ 2) ≤ 1 := min_le_left _ _
    nlinarith
  rw [hcongr] at hhi
  have hK : (γ - 1) * (n : ℝ) * (c ^ ((γ - 2) / 2) * (1 / (4 - γ) + 1 / (γ - 2)))
      = K1 γ * n * c ^ ((γ - 2) / 2) := by rw [K1]; ring
  linarith

/-- Lemma `lemma:whaloweight`, Step 5 (`E₂`): with `w* > 0` and
`E₂ = ∑_{i : w* w_i > S/2} w_i` (the heavy vertices, `w_i > S/(2w*)`),
`E₂ ≤ w_max + (γ-1)/(γ-2) · n (2w*/S)^(γ-2)`. -/
theorem whaloweight_E2_bound (h2 : 2 < γ) (hn : 1 ≤ n) {ws : ℝ} (hws : 0 < ws) :
    ∑ i ∈ univ.filter (fun i => ¬ ws * wt γ n i ≤ Ssum γ n / 2), wt γ n i
      ≤ wmax γ n + (γ - 1) / (γ - 2) * n * (2 * ws / Ssum γ n) ^ (γ - 2) := by
  have hγ1 : 1 < γ := by linarith
  have hS := S_pos hγ1 hn
  have hwm := one_le_wmax hγ1 hn
  set T := Ssum γ n / (2 * ws) with hT
  have hT0 : 0 < T := div_pos hS (by linarith)
  set F : ℝ → ℝ := fun y => (Ioi T).indicator (fun y => y) y with hF
  have hiff : ∀ y, ¬ ws * y ≤ Ssum γ n / 2 ↔ y ∈ Ioi T := by
    intro y
    rw [Set.mem_Ioi, hT, div_lt_iff₀ (by linarith), not_le]
    constructor <;> intro h <;> linarith
  have hsum : ∑ i ∈ univ.filter (fun i => ¬ ws * wt γ n i ≤ Ssum γ n / 2), wt γ n i
      = ∑ i, F (wt γ n i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hF, Set.indicator_apply]
    have := hiff (wt γ n i)
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hF0 : ∀ y, 1 ≤ y → 0 ≤ F y := fun y hy => by
    simp only [hF, Set.indicator_apply]; split_ifs <;> linarith
  have hFm : MonotoneOn F (Ici 1) := by
    intro y hy z hz hyz
    have hy' : (1 : ℝ) ≤ y := hy
    simp only [hF, Set.indicator_apply, Set.mem_Ioi]
    split_ifs with h1 h2 <;> linarith
  obtain ⟨-, hhi⟩ := sum_F_bounds hγ1 hn hF0 hFm
  have hcongr : ∫ y in (1 : ℝ)..wmax γ n, F y * y ^ (-γ)
      = ∫ y in (1 : ℝ)..wmax γ n, (Ioi T).indicator (fun y => y ^ (1 - γ)) y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 := pos_of_mem_uIcc hwm hy
    simp only [hF, Set.indicator_apply]
    split_ifs
    · exact y_mul_rpow_neg hy0
    · exact zero_mul _
  have hE := whaloweight_step5_E2_integral h2 hT0 hwm
  have hcoef : 0 ≤ (γ - 1) * (n : ℝ) := by have : 0 < γ - 1 := by linarith
                                           positivity
  have hb := mul_le_mul_of_nonneg_left hE hcoef
  have heq := whaloweight_step5_E2_eq (γ := γ) (n := (n : ℝ)) hS hws
  rw [← hT] at heq
  have hFw : F (wmax γ n) ≤ wmax γ n := by
    simp only [hF, Set.indicator_apply]; split_ifs <;> linarith
  rw [hcongr] at hhi
  rw [hsum]
  linarith

theorem wt_le_wstar {X : Finset (Fin n)} (hX : X.Nonempty) {u : Fin n} (hu : u ∈ X) :
    wt γ n u ≤ wstar γ n X hX :=
  Finset.le_sup' (wt γ n) hu

theorem wstar_pos (hγ : 1 < γ) {X : Finset (Fin n)} (hX : X.Nonempty) :
    0 < wstar γ n X hX := by
  obtain ⟨x, hx⟩ := hX
  exact lt_of_lt_of_le (wt_pos hγ x) (wt_le_wstar _ hx)

/-- The two-sided bound on `H(X)` quoted in the proof of Lemma `lemma:uniform`
("The proofs of the two lemmas give"), assembled from Steps 1-5 of the proof
of **Lemma `lemma:whaloweight`**: for `γ ∈ (2,3)`, every `n ≥ 1` and every
nonempty `X`, with `w* = max_{x∈X} w_x`,
`H(X) ≥ (γ-1) n (W/S)^(γ-2) J - W` and
`H(X) ≤ 3 w_max + (γ-1) n (W/S)^(γ-2) J + K₁ n (w* W/S²)^((γ-2)/2)
         + (γ-1)/(γ-2) · n (2w*/S)^(γ-2)`
(one `w_max` from each of `L`, `E₁`, `E₂`). -/
theorem whaloweight_H_bounds (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) {X : Finset (Fin n)}
    (hX : X.Nonempty) :
    (γ - 1) * n * (Wt γ n X / Ssum γ n) ^ (γ - 2) * Jint γ n X - Wt γ n X ≤ Hw γ n X ∧
      Hw γ n X ≤ 3 * wmax γ n + (γ - 1) * n * (Wt γ n X / Ssum γ n) ^ (γ - 2) * Jint γ n X
        + K1 γ * n * (wstar γ n X hX * Wt γ n X / Ssum γ n ^ 2) ^ ((γ - 2) / 2)
        + (γ - 1) / (γ - 2) * n * (2 * wstar γ n X hX / Ssum γ n) ^ (γ - 2) := by
  have hγ1 : 1 < γ := by linarith
  have hS := S_pos hγ1 hn
  have hW := W_pos hγ1 hX
  have hws := wstar_pos hγ1 hX
  obtain ⟨hLlo, hLhi⟩ := whaloweight_L_bounds h2 hn hX
  constructor
  · have h1 := whaloweight_step1_H (wt γ n) (fun v => wt γ n v * Wt γ n X / Ssum γ n)
      (fun v => 1 - ∏ u ∈ X, (1 - pr γ n u v)) X (fun v => (wt_pos hγ1 v).le)
      (fun v _ => pervertex_lower hγ1 hn X v)
    have : ∑ v ∈ X, wt γ n v = Wt γ n X := rfl
    unfold Hw
    linarith
  · set ws := wstar γ n X hX
    set c := ws * Wt γ n X / Ssum γ n ^ 2 with hc_def
    have hc : 0 < c := by positivity
    have hsum := whaloweight_step2_sum (wt γ n) (fun v => 1 - ∏ u ∈ X, (1 - pr γ n u v))
      (fun v => 1 - exp (-(wt γ n v * Wt γ n X / Ssum γ n)))
      (fun v => min 1 (c * wt γ n v ^ 2)) X (fun v => ws * wt γ n v ≤ Ssum γ n / 2)
      (fun v => (wt_pos hγ1 v).le)
      (fun v => by
        have : exp (-(wt γ n v * Wt γ n X / Ssum γ n)) ≤ 1 :=
          exp_le_one_iff.mpr (by have := wt_pos hγ1 v; simp only [neg_nonpos]; positivity)
        linarith)
      (fun v => le_min zero_le_one (by positivity))
      (fun v _ hl => by
        have hl' := whaloweight_step2_light (wt γ n) X (Ssum γ n) ws v hS
          (fun u _ => (wt_pos hγ1 u).le) (fun u hu => wt_le_wstar (γ := γ) hX hu)
          (wt_pos hγ1 v).le hl
        have hprod : ∏ u ∈ X, (1 - pr γ n u v) = ∏ u ∈ X, (1 - wt γ n u * wt γ n v / Ssum γ n) := by
          refine Finset.prod_congr rfl fun u hu => ?_
          unfold pr
          rw [min_eq_left]
          rw [div_le_one hS]
          have := mul_le_mul_of_nonneg_right (wt_le_wstar (γ := γ) hX hu) (wt_pos hγ1 v).le
          linarith
        rw [hprod]
        have hcw : ws * (∑ u ∈ X, wt γ n u) / Ssum γ n ^ 2 * wt γ n v ^ 2
            = c * wt γ n v ^ 2 := rfl
        rw [hcw] at hl'
        exact hl')
      (fun v _ _ => by
        have := prod_nonneg' (γ := γ) X v
        linarith)
    have hE1 := whaloweight_E1_bound h2 h3 hn hc
    have hE2 := whaloweight_E2_bound h2 hn hws
    unfold Hw
    linarith

/-- Step 4 of the proof of **Lemma `lemma:whaloweight`** (as quoted in the
proof of Lemma `lemma:uniform`): `0 ≤ Γ(3-γ)/(γ-2) - J ≤
(W/S)^(3-γ)/(3-γ) + (w_max W/S)^(2-γ)/(γ-2)`. -/
theorem whaloweight_J_bounds (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) {X : Finset (Fin n)}
    (hX : X.Nonempty) :
    0 ≤ Real.Gamma (3 - γ) / (γ - 2) - Jint γ n X ∧
      Real.Gamma (3 - γ) / (γ - 2) - Jint γ n X
        ≤ (Wt γ n X / Ssum γ n) ^ (3 - γ) / (3 - γ)
          + (wmax γ n * (Wt γ n X / Ssum γ n)) ^ (2 - γ) / (γ - 2) := by
  have hγ1 : 1 < γ := by linarith
  have ha : 0 < Wt γ n X / Ssum γ n := div_pos (W_pos hγ1 hX) (S_pos hγ1 hn)
  have hwm := one_le_wmax hγ1 hn
  exact whaloweight_step4_gamma_bounds h2 h3 ha (mul_pos (by linarith) ha)

end whaloweight

/-! ### Lemma `lemma:uniform` -/

/-- The explicit constant of Lemma `lemma:uniform`:
`C = 1 + C_γ + (γ-1)/(γ-2)
     + ((γ-1)(1/(3-γ) + 1/(γ-2)) + 4 + K₁ + (γ-1)/(γ-2) · 2^(γ-2)) / Γ(3-γ)`. -/
noncomputable def Cunif (γ : ℝ) : ℝ :=
  1 + Cγ γ + (γ - 1) / (γ - 2)
    + ((γ - 1) * (1 / (3 - γ) + 1 / (γ - 2)) + 4 + K1 γ
        + (γ - 1) / (γ - 2) * (2 : ℝ) ^ (γ - 2)) / Real.Gamma (3 - γ)

section uniform

variable {γ : ℝ} {n : ℕ}

/-- `S = n^ρ ∑_{i=1}^n i^(-ρ)`, the form used in `eqn:S-sharp`. -/
theorem Ssum_eq :
    Ssum γ n = (n : ℝ) ^ (1 / (γ - 1)) * ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-(1 / (γ - 1))) := by
  rw [Ssum, sum_wt_eq (fun y => y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv]

/-- **Lemma `lemma:uniform`** (deterministic form, explicit constants): let
`a = min(3-γ, (γ-2)/2)`, `b = (γ-2)/(γ-1)` and `C = Cunif γ`. For `γ ∈ (2,3)`,
every `n ≥ 1` (so `n₀ = 1`), every `θ ∈ (0,1]` and every nonempty `X` with
`W/S ≤ θ`, `w_max W/S ≥ 1/θ` and `w* ≤ θ W`,
`|φ(X) - W| ≤ (C θ^a + C n^(-b)) W` and `|H(X) - M| ≤ (C θ^a + C n^(-b)) M`. -/
theorem uniform (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {X : Finset (Fin n)} (hX : X.Nonempty)
    (c1 : Wt γ n X / Ssum γ n ≤ θ) (c2 : 1 / θ ≤ wmax γ n * Wt γ n X / Ssum γ n)
    (c3 : wstar γ n X hX ≤ θ * Wt γ n X) :
    |phi γ n X - Wt γ n X|
        ≤ (Cunif γ * θ ^ min (3 - γ) ((γ - 2) / 2)
            + Cunif γ * (n : ℝ) ^ (-((γ - 2) / (γ - 1)))) * Wt γ n X ∧
      |Hw γ n X - Mval γ n X|
        ≤ (Cunif γ * θ ^ min (3 - γ) ((γ - 2) / 2)
            + Cunif γ * (n : ℝ) ^ (-((γ - 2) / (γ - 1)))) * Mval γ n X := by
  have hγ1 : 1 < γ := by linarith
  have hg2 : 0 < γ - 2 := by linarith
  have hg1 : 0 < γ - 1 := by linarith
  have hg3 : 0 < 3 - γ := by linarith
  have hS := S_pos hγ1 hn
  have hW := W_pos hγ1 hX
  have hws := wstar_pos hγ1 hX
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnS := n_le_S (γ := γ) (n := n) hγ1
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos hg3
  obtain ⟨hHlo, hHhi⟩ := whaloweight_H_bounds h2 h3 hn hX
  obtain ⟨hD0, hD1⟩ := whaloweight_J_bounds h2 h3 hn hX
  obtain ⟨hsl, hsh⟩ := CliqueSteps.S_sharp h2 n hn
  rw [← Ssum_eq] at hsl hsh
  set G := Real.Gamma (3 - γ) with hG_def
  set W := Wt γ n X with hW_def
  set S := Ssum γ n with hS_def
  set wm := wmax γ n with hwm_def
  set ws := wstar γ n X hX with hws_def
  set α := min (3 - γ) ((γ - 2) / 2) with hα
  set t := θ ^ α with ht_def
  set e := (n : ℝ) ^ (-((γ - 2) / (γ - 1))) with he_def
  have hwm1 : 1 ≤ wm := one_le_wmax hγ1 hn
  have hwm0 : 0 < wm := by linarith
  have ht0 : 0 ≤ t := Real.rpow_nonneg hθ0.le _
  have he0 : 0 ≤ e := Real.rpow_nonneg hn0.le _
  obtain ⟨hα1, hα2, hα3, hα4⟩ := rate_exponent_min (γ := γ) h2
  have hθt : θ ≤ t := by
    have := rate_rpow_le hθ0 hθ1 hα1; rwa [Real.rpow_one] at this
  have hθ3 : θ ^ (3 - γ) ≤ t := rate_rpow_le hθ0 hθ1 hα2
  have hθ2 : θ ^ (γ - 2) ≤ t := rate_rpow_le hθ0 hθ1 hα3
  have hθh : θ ^ ((γ - 2) / 2) ≤ t := rate_rpow_le hθ0 hθ1 hα4
  have ha0 : 0 < W / S := div_pos hW hS
  -- `w_max / S ≤ w_max / n = n^(-b)`
  have hwe : wm / S ≤ e := by
    rw [he_def, ← wmax_div_n hγ1.ne' hn0]
    exact wmax_div_S_le hwm0.le hn0 hnS
  have hCγ := Cγ_pos h2 h3
  have hK1 : 0 < K1 γ := by
    unfold K1
    have : 0 < 4 - γ := by linarith
    positivity
  have h2p : 0 < (2 : ℝ) ^ (γ - 2) := by positivity
  -- the constant dominates every coefficient
  have hA : 0 < (γ - 1) / (γ - 2) := div_pos hg1 hg2
  have hB : 0 ≤ ((γ - 1) * (1 / (3 - γ) + 1 / (γ - 2)) + 4 + K1 γ
        + (γ - 1) / (γ - 2) * (2 : ℝ) ^ (γ - 2)) / G := by positivity
  have hC : Cunif γ = 1 + Cγ γ + (γ - 1) / (γ - 2)
      + ((γ - 1) * (1 / (3 - γ) + 1 / (γ - 2)) + 4 + K1 γ
        + (γ - 1) / (γ - 2) * (2 : ℝ) ^ (γ - 2)) / G := rfl
  constructor
  · -- `φ`
    obtain ⟨hlo, hhi⟩ := whalo h2 h3 hn hX
    have hup : phi γ n X ≤ W := by
      have : W * (1 - W / S) ≤ W := by
        have := mul_le_mul_of_nonneg_left (show 1 - W / S ≤ 1 by linarith) hW.le
        linarith
      linarith
    rw [abs_of_nonpos (by linarith)]
    have hpow : (W / S) ^ (γ - 2) ≤ t :=
      le_trans (Real.rpow_le_rpow ha0.le c1 hg2.le) hθ2
    have hbr : W / S + wm / S + Cγ γ * (W / S) ^ (γ - 2) ≤ (1 + Cγ γ) * t + e := by
      have := mul_le_mul_of_nonneg_left hpow hCγ.le
      linarith
    have hk : (1 + Cγ γ) * t + e ≤ Cunif γ * t + Cunif γ * e := by
      have h1 : 1 + Cγ γ ≤ Cunif γ := by rw [hC]; linarith
      have h1' : 1 ≤ Cunif γ := by linarith
      have := mul_le_mul_of_nonneg_right h1 ht0
      have := mul_le_mul_of_nonneg_right h1' he0
      linarith
    have := mul_le_mul_of_nonneg_left (le_trans hbr hk) hW.le
    have e1 : W * (1 - W / S - wm / S - Cγ γ * (W / S) ^ (γ - 2))
        = W - W * (W / S + wm / S + Cγ γ * (W / S) ^ (γ - 2)) := by ring
    have e2 : (Cunif γ * t + Cunif γ * e) * W = W * (Cunif γ * t + Cunif γ * e) := by ring
    rw [e1] at hlo
    rw [e2]
    linarith
  · -- `H`
    set M := Mval γ n X with hM_def
    have hMeq : M = G * S * (W / S) ^ (γ - 2) := rfl
    have hM : 0 < M := by rw [hMeq]; positivity
    set J := Jint γ n X
    set main := (γ - 1) * n * (W / S) ^ (γ - 2) * J with hmain
    -- (i) the main term
    have hmt := uniform_main_term (J := J) h2 h3 hW hS hn0.le hnS hD0
    have hss := uniform_S_sharp h2 hn0 hnS hsl (by
      have : 0 ≤ (n : ℝ) ^ (1 / (γ - 1)) / (γ - 2) := by positivity
      linarith)
    rw [wmax_div_n hγ1.ne' hn0] at hss
    have hD : Real.Gamma (3 - γ) / (γ - 2) - J ≤ t / (3 - γ) + t / (γ - 2) := by
      have h1 : (W / S) ^ (3 - γ) ≤ t :=
        le_trans (Real.rpow_le_rpow ha0.le c1 hg3.le) hθ3
      have hk1 : 1 / θ ≤ wm * (W / S) := by rw [← mul_div_assoc]; exact c2
      have h2' : (wm * (W / S)) ^ (2 - γ) ≤ θ ^ (γ - 2) := by
        calc (wm * (W / S)) ^ (2 - γ) ≤ (1 / θ) ^ (2 - γ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by linarith)
          _ = θ ^ (γ - 2) := by
              rw [one_div, Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le]; ring_nf
      have := div_le_div_of_nonneg_right h1 hg3.le
      have := div_le_div_of_nonneg_right (le_trans h2' hθ2) hg2.le
      linarith
    have hq : |main / M - 1| ≤ (γ - 1) / (γ - 2) * e + (γ - 1) / G * (t / (3 - γ) + t / (γ - 2)) := by
      have := mul_le_mul_of_nonneg_left hD (div_nonneg hg1.le hG.le)
      exact le_trans hmt (by rw [← he_def] at hss; linarith)
    -- (ii) `W/M`
    have hWM : W ≤ t / G * M := by
      have h := whaloweight_step5_W_div_M (γ := γ) hW hS
      rw [← hMeq] at h
      rw [← div_le_iff₀ hM, h]
      exact div_le_div_of_nonneg_right
        (le_trans (Real.rpow_le_rpow ha0.le c1 hg3.le) hθ3) hG.le
    -- (iii) `w_max/M`
    have hwM : wm ≤ t / G * M := by
      obtain ⟨h1, -⟩ := uniform_wmax_div_M_eq (γ := γ) hW hS hwm0
      rw [← hMeq] at h1
      have hSθ : S / (wm * W) ≤ θ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hθ0, mul_comm, ← mul_div_assoc, le_div_iff₀ hS] at c2
        linarith
      have hwS : wm ^ (γ - 1) ≤ S := by
        rw [hwm_def, wmax, wmax_rpow hγ1.ne' (Nat.cast_nonneg n)]; exact hnS
      have h2' := uniform_wmax_term_le h2 hW hS hwm0 hwS hSθ
      rw [← div_le_iff₀ hM, h1]
      calc 1 / G * (wm / S * (S / W) ^ (γ - 2)) ≤ 1 / G * t :=
            mul_le_mul_of_nonneg_left (le_trans h2' hθ2) (by positivity)
        _ = t / G := by ring
    -- (iv) the `E₁` term
    have hE1M : n * (ws * W / S ^ 2) ^ ((γ - 2) / 2) ≤ t / G * M := by
      obtain ⟨h1, h1'⟩ := whaloweight_step5_E1_ratio_le (θ := θ) h2 h3 hW hS hws hnS
      rw [← hMeq] at h1
      rw [← div_le_iff₀ hM]
      exact le_trans (le_trans h1 (h1' c3)) (div_le_div_of_nonneg_right hθh hG.le)
    -- (v) the `E₂` term
    have hE2M : n * (2 * ws / S) ^ (γ - 2) ≤ (2 : ℝ) ^ (γ - 2) * t / G * M := by
      have h1 := uniform_E2_term_le h2 h3 hW hS hws hn0.le hnS c3
      rw [← hMeq] at h1
      rw [← div_le_iff₀ hM]
      refine le_trans h1 (div_le_div_of_nonneg_right ?_ hG.le)
      rw [Real.mul_rpow (by norm_num) hθ0.le]
      exact mul_le_mul_of_nonneg_left hθ2 h2p.le
    -- assembling
    have hmainM : main - M = (main / M - 1) * M := by field_simp
    have hR1 : main - M ≤ |main / M - 1| * M := by
      rw [hmainM]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hM.le
    have hR2 : M - main ≤ |main / M - 1| * M := by
      have : M - main = -(main / M - 1) * M := by linear_combination -hmainM
      rw [this]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hM.le
    have hqM := mul_le_mul_of_nonneg_right hq hM.le
    have hE1K := mul_le_mul_of_nonneg_left hE1M hK1.le
    have hE2K := mul_le_mul_of_nonneg_left hE2M hA.le
    have hE1e : K1 γ * n * (ws * W / S ^ 2) ^ ((γ - 2) / 2)
        = K1 γ * (n * (ws * W / S ^ 2) ^ ((γ - 2) / 2)) := by ring
    have hE2e : (γ - 1) / (γ - 2) * n * (2 * ws / S) ^ (γ - 2)
        = (γ - 1) / (γ - 2) * (n * (2 * ws / S) ^ (γ - 2)) := by ring
    have htot : |Hw γ n X - M| ≤ (γ - 1) / (γ - 2) * (e * M)
        + ((γ - 1) * (1 / (3 - γ) + 1 / (γ - 2)) + 4 + K1 γ
          + (γ - 1) / (γ - 2) * (2 : ℝ) ^ (γ - 2)) / G * (t * M) := by
      have hexp : ((γ - 1) / (γ - 2) * e + (γ - 1) / G * (t / (3 - γ) + t / (γ - 2))) * M
          + t / G * M + 3 * (t / G * M) + K1 γ * (t / G * M)
          + (γ - 1) / (γ - 2) * ((2 : ℝ) ^ (γ - 2) * t / G * M)
          = (γ - 1) / (γ - 2) * (e * M)
            + ((γ - 1) * (1 / (3 - γ) + 1 / (γ - 2)) + 4 + K1 γ
              + (γ - 1) / (γ - 2) * (2 : ℝ) ^ (γ - 2)) / G * (t * M) := by
        field_simp; ring
      have hp1 : 0 ≤ t / G * M := by positivity
      have hp2 : 0 ≤ K1 γ * (t / G * M) := mul_nonneg hK1.le hp1
      have hp3 : 0 ≤ (γ - 1) / (γ - 2) * ((2 : ℝ) ^ (γ - 2) * t / G * M) := by positivity
      rw [abs_le]; constructor <;> linarith
    have heM : 0 ≤ e * M := mul_nonneg he0 hM.le
    have htM : 0 ≤ t * M := mul_nonneg ht0 hM.le
    have hk1 : (γ - 1) / (γ - 2) ≤ Cunif γ := by rw [hC]; linarith
    have hk2 : ((γ - 1) * (1 / (3 - γ) + 1 / (γ - 2)) + 4 + K1 γ
          + (γ - 1) / (γ - 2) * (2 : ℝ) ^ (γ - 2)) / G ≤ Cunif γ := by rw [hC]; linarith
    have := mul_le_mul_of_nonneg_right hk1 heM
    have := mul_le_mul_of_nonneg_right hk2 htM
    have hfin : (Cunif γ * t + Cunif γ * e) * M = Cunif γ * (t * M) + Cunif γ * (e * M) := by ring
    rw [hfin]
    linarith

/-- **Lemma `lemma:uniform`**, existential form as stated in the paper: there
are `C` and `n₀` depending only on `γ` (here `C = Cunif γ`, `n₀ = 1`) such
that for all `n ≥ n₀`, `θ ∈ (0,1]` and nonempty `X` satisfying
`eqn:theta-conditions`, both relative error bounds hold. -/
theorem uniform_exists (h2 : 2 < γ) (h3 : γ < 3) :
    ∃ C n0 : ℝ, ∀ n : ℕ, n0 ≤ n → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∀ (X : Finset (Fin n)) (hX : X.Nonempty),
        Wt γ n X / Ssum γ n ≤ θ → 1 / θ ≤ wmax γ n * Wt γ n X / Ssum γ n →
        wstar γ n X hX ≤ θ * Wt γ n X →
        |phi γ n X - Wt γ n X|
            ≤ (C * θ ^ min (3 - γ) ((γ - 2) / 2)
                + C * (n : ℝ) ^ (-((γ - 2) / (γ - 1)))) * Wt γ n X ∧
          |Hw γ n X - Mval γ n X|
            ≤ (C * θ ^ min (3 - γ) ((γ - 2) / 2)
                + C * (n : ℝ) ^ (-((γ - 2) / (γ - 1)))) * Mval γ n X :=
  ⟨Cunif γ, 1, fun n hn θ hθ0 hθ1 X hX c1 c2 c3 =>
    uniform h2 h3 (by exact_mod_cast hn) hθ0 hθ1 hX c1 c2 c3⟩

end uniform

end HaloAssembly

end ChungLuShells
