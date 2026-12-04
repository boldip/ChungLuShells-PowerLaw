/-
  The halo of the central clique on the concrete probability space: the probabilistic part
  of Theorems `thm:central-halo-size` and `thm:central-halo-weight`
  (Section `sec:halocentralclique` and Appendix `app:proofs`), with no probabilistic
  hypothesis left.

  * Part 1: the threshold `h_n` (vertices of paper index `≤ h_n` are adjacent to vertex `1`
    with probability one), the almost sure event `Good` (`C̄_n ⊆ C_n` and all the
    probability-one edges towards vertex `1` are present).
  * Part 2: the terms `A`, `B`, `R`, `Y_n`, `Y^(w)_n`, `R^(w)` of the two proofs and the
    pointwise bounds `eq:R-bound` and `eq:Rw-bound` on the event `Good`.
  * Part 3: the expectation bounds: union bound and `eq:greedy-independence` for `E[Y_n]`
    and `E[Y^(w)_n]`, the identity `φ(C̄_n) = (h_n - i_max) + E[B]`, `Var(B) ≤ E[B]`,
    `Var(W(∂C̄_n)) ≤ w_{h_n+1} E[W(∂C̄_n)]`.
  * Part 4: the hypothesis-free Theorems `thm:central-halo-size` and
    `thm:central-halo-weight` (`2 < γ < 3`), with the laws of large numbers stated for the
    family of spaces `Ω n` (`ProbFamily.TendstoInProb`), and the family-of-spaces forms of
    Theorem `thm:maincliquehalo` and Corollary `cor:certified-halo-weight`.
-/
import Mathlib
import ChungLuShells.CLModel
import ChungLuShells.GreedyClique
import ChungLuShells.ProbFamily
import ChungLuShells.AsymModel

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Real
open scoped ENNReal

namespace ChungLuShells

namespace CentralHaloProb

open CLModel HaloAssembly AsymWeights GreedyClique ProbFamily

variable {γ : ℝ} {n : ℕ}

/-! ### Part 1: the threshold `h_n` and the almost sure event -/

/-- `i_max ≤ h_n`, that is `⌊x_n⌋ ≤ ⌊x_n²⌋`. -/
theorem imax_le_hn (γ : ℝ) (n : ℕ) : imax γ n ≤ hn γ n := by
  unfold imax hn
  rcases lt_or_ge (xn γ n) 1 with h | h
  · rw [Nat.floor_eq_zero.2 h]; exact Nat.zero_le _
  · exact Nat.floor_mono (by nlinarith)

/-- The role of `h_n` (Section `sec:halocentralclique`): "a vertex `i` is deterministically
adjacent to vertex `1` if `i ≤ x_n²`". Here `u` is the vertex of paper index `1` and `i` has
paper index `i + 1 ≤ h_n`. -/
theorem pr_eq_one_of_lt_hn (h2 : 2 < γ) {u i : Fin n} (hu : (u : ℕ) = 0)
    (hi : (i : ℕ) < hn γ n) : pr γ n u i = 1 := by
  rw [pr_eq_pij h2, CliqueSteps.pij]
  refine min_eq_right ?_
  have hi' : ((i : ℕ) : ℝ) + 1 ≤ xn γ n ^ 2 := by
    have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (hn γ n : ℝ) := by exact_mod_cast hi
    have h2' : ((hn γ n : ℕ) : ℝ) ≤ xn γ n ^ 2 := Nat.floor_le (by positivity)
    push_cast at h1
    linarith
  refine Real.one_le_rpow ?_ (by have : 0 < γ - 1 := by linarith
                                 positivity)
  rw [hu, one_le_div (by positivity)]
  simpa using hi'

/-- The vertices of paper index in `(i_max, h_n]`. -/
noncomputable def Low (γ : ℝ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => imax γ n ≤ (i : ℕ) ∧ (i : ℕ) < hn γ n

/-- The vertices of paper index `> h_n`. -/
noncomputable def Hi (γ : ℝ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => hn γ n ≤ (i : ℕ)

theorem mem_Low {i : Fin n} : i ∈ Low γ n ↔ imax γ n ≤ (i : ℕ) ∧ (i : ℕ) < hn γ n := by
  simp [Low]

theorem mem_Hi {i : Fin n} : i ∈ Hi γ n ↔ hn γ n ≤ (i : ℕ) := by
  simp [Hi]

theorem disjoint_Hi_Cbar (γ : ℝ) (n : ℕ) : Disjoint (Hi γ n) (Cbar γ n) := by
  have := imax_le_hn γ n
  refine Finset.disjoint_left.2 fun i hi hc => ?_
  have := mem_Hi.1 hi
  have := mem_Cbar.1 hc
  omega

theorem disjoint_Low_Hi (γ : ℝ) (n : ℕ) : Disjoint (Low γ n) (Hi γ n) := by
  refine Finset.disjoint_left.2 fun i hi hc => ?_
  have := mem_Hi.1 hc
  have := (mem_Low.1 hi).2
  omega

theorem compl_Cbar_eq (γ : ℝ) (n : ℕ) : (Cbar γ n)ᶜ = Low γ n ∪ Hi γ n := by
  have := imax_le_hn γ n
  ext i
  simp only [Finset.mem_compl, mem_Cbar, Finset.mem_union, mem_Low, mem_Hi]
  omega

/-- `#{i : i_max < i ≤ h_n} ≤ h_n - i_max` (with equality as soon as `h_n ≤ n`). -/
theorem card_Low_le (γ : ℝ) (n : ℕ) :
    ((Low γ n).card : ℝ) ≤ (hn γ n : ℝ) - imax γ n := by
  have hle := imax_le_hn γ n
  have h : (Low γ n).card ≤ (Finset.Ico (imax γ n) (hn γ n)).card :=
    Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℕ))
      (fun i hi => by
        have := mem_Low.1 (Finset.mem_coe.1 hi)
        simp only [Finset.coe_Ico, Set.mem_Ico]; exact this)
      (fun a _ b _ hab => Fin.ext hab)
  rw [Nat.card_Ico] at h
  have h' : ((Low γ n).card : ℝ) ≤ ((hn γ n - imax γ n : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_sub hle] at h'

/-- The event on which the pointwise bounds `eq:R-bound` and `eq:Rw-bound` hold: the
certified clique is contained in the central clique, and every vertex of paper index in
`(i_max, h_n]` is adjacent to the certified clique (through vertex `1`). -/
def Good (γ : ℝ) (ω : Ω n) : Prop :=
  Cbar γ n ⊆ greedy ω ∧
    ∀ i : Fin n, (i : ℕ) < hn γ n → i ∉ Cbar γ n → ∃ u ∈ Cbar γ n, adj ω u i

/-- The event `Good` has probability one as soon as the certified clique is nonempty:
`C̄_n ⊆ C_n` almost surely, and "every vertex `i ≤ h_n` belongs to `C_n ∪ ∂C_n`"
(Section `sec:halocentralclique`). -/
theorem ae_good (h2 : 2 < γ) (hne : (Cbar γ n).Nonempty) : ∀ᵐ ω ∂(μ γ n), Good γ ω := by
  obtain ⟨v, hv⟩ := hne
  have hn0 : 0 < n := v.pos
  have hu : (⟨0, hn0⟩ : Fin n) ∈ Cbar γ n :=
    mem_Cbar.2 (lt_of_le_of_lt (Nat.zero_le _) (mem_Cbar.1 hv))
  have hall : ∀ᵐ ω ∂(μ γ n), ∀ i : Fin n, (i : ℕ) < hn γ n → adj ω ⟨0, hn0⟩ i :=
    ae_all_iff.2 fun i => by
      by_cases hi : (i : ℕ) < hn γ n
      · filter_upwards [ae_adj_CL (pr_eq_one_of_lt_hn h2 (u := ⟨0, hn0⟩) rfl hi)] with ω h _
          using h
      · exact ae_of_all _ fun ω h => absurd h hi
  filter_upwards [ae_Cbar_subset_greedy h2 n, hall] with ω h1 h2
  exact ⟨h1, fun i hi _ => ⟨_, hu, h2 i hi⟩⟩

/-! ### Part 2: the terms of the two proofs and the pointwise bounds -/

/-- The term `A` of `eq:halo-decompose`: the number of vertices of paper index in
`(i_max, h_n]` outside the central clique. -/
noncomputable def Aterm (γ : ℝ) (ω : Ω n) : ℝ :=
  ∑ i ∈ Low γ n, if i ∉ greedy ω then (1 : ℝ) else 0

/-- The term `B` of `eq:halo-decompose`: the number of vertices of paper index `> h_n`
adjacent to the certified clique. -/
noncomputable def Bterm (γ : ℝ) (ω : Ω n) : ℝ :=
  haloSum (fun _ => 1) (Hi γ n) (Cbar γ n) ω

/-- The correction `R` making `eq:halo-decompose` exact: `|∂C_n| = A + B + R`. -/
noncomputable def Rterm (γ : ℝ) (ω : Ω n) : ℝ :=
  ((halo ω (greedy ω)).card : ℝ) - Aterm γ ω - Bterm γ ω

/-- The "undercounted" vertices of the proofs of Theorems `thm:central-halo-size` and
`thm:central-halo-weight`: outside `C_n`, not adjacent to `C̄_n`, but adjacent to some vertex
of `D_n = C_n \ C̄_n`. -/
def Under (γ : ℝ) (ω : Ω n) (i : Fin n) : Prop :=
  i ∉ greedy ω ∧ i ∉ halo ω (Cbar γ n) ∧ ∃ j ∈ D γ ω, adj ω i j

open Classical in
/-- `Y_n`: the number of undercounted vertices of paper index `> h_n`. -/
noncomputable def Yterm (γ : ℝ) (ω : Ω n) : ℝ :=
  ∑ i ∈ Hi γ n, if Under γ ω i then (1 : ℝ) else 0

open Classical in
/-- `Y^(w)_n`: the total weight of the undercounted vertices of paper index `> h_n`. -/
noncomputable def Ywterm (γ : ℝ) (ω : Ω n) : ℝ :=
  ∑ i ∈ Hi γ n, wt γ n i * if Under γ ω i then (1 : ℝ) else 0

/-- The correction `R^(w) = W(∂C_n) - W(∂C̄_n)` of the proof of Theorem
`thm:central-halo-weight`. -/
noncomputable def Rwterm (γ : ℝ) (ω : Ω n) : ℝ :=
  Wt γ n (halo ω (greedy ω)) - Wt γ n (halo ω (Cbar γ n))

theorem card_halo_eq_sum (ω : Ω n) (X : Finset (Fin n)) :
    ((halo ω X).card : ℝ) = ∑ i, haloInd ω X i := by
  simp [haloInd]

theorem Wt_halo_eq_sum (γ : ℝ) (ω : Ω n) (X : Finset (Fin n)) :
    Wt γ n (halo ω X) = ∑ i, wt γ n i * haloInd ω X i := by
  simp [Wt, haloInd]

theorem card_eq_sum_ind (X : Finset (Fin n)) :
    (X.card : ℝ) = ∑ i, if i ∈ X then (1 : ℝ) else 0 := by
  simp

theorem Wt_eq_sum_ind (γ : ℝ) (X : Finset (Fin n)) :
    Wt γ n X = ∑ i, wt γ n i * if i ∈ X then (1 : ℝ) else 0 := by
  simp [Wt]

open Classical in
/-- Per-vertex form of `eq:Rw-bound` (and of the part of `eq:R-bound` beyond `h_n`): on the
event `Good`, the indicators of `i ∈ ∂C_n` and of `i ∈ ∂C̄_n` differ only if `i ∈ D_n`
(overcounted) or if `i` is an undercounted vertex, which then has paper index `> h_n`. -/
theorem haloInd_diff_le {ω : Ω n} (hG : Good γ ω) (i : Fin n) :
    |haloInd ω (greedy ω) i - haloInd ω (Cbar γ n) i| ≤
      (if hn γ n ≤ (i : ℕ) then (if Under γ ω i then (1 : ℝ) else 0) else 0)
        + (if i ∈ D γ ω then (1 : ℝ) else 0) := by
  obtain ⟨hsub, hlow⟩ := hG
  have hy0 : (0 : ℝ) ≤ (if hn γ n ≤ (i : ℕ) then (if Under γ ω i then (1 : ℝ) else 0) else 0) := by
    split_ifs <;> norm_num
  have hd0 : (0 : ℝ) ≤ (if i ∈ D γ ω then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hC : i ∈ greedy ω
  · rw [haloInd_of_mem hC]
    by_cases hCb : i ∈ Cbar γ n
    · rw [haloInd_of_mem hCb, sub_zero, abs_zero]; linarith
    · have hD : i ∈ D γ ω := mem_D.2 ⟨hC, hCb⟩
      have h0 := haloInd_nonneg ω (Cbar γ n) i
      have h1 := haloInd_le_one ω (Cbar γ n) i
      rw [ite_eq_left hD, zero_sub, abs_neg, abs_of_nonneg h0]; linarith
  · have hCb : i ∉ Cbar γ n := fun h => hC (hsub h)
    by_cases hb : i ∈ halo ω (Cbar γ n)
    · have hc : i ∈ halo ω (greedy ω) := by
        obtain ⟨_, u, hu, hadj⟩ := mem_halo.1 hb
        exact mem_halo.2 ⟨hC, u, hsub hu, hadj⟩
      have e1 : haloInd ω (greedy ω) i = 1 := ite_eq_left hc
      have e2 : haloInd ω (Cbar γ n) i = 1 := ite_eq_left hb
      rw [e1, e2, sub_self, abs_zero]; linarith
    · have e2 : haloInd ω (Cbar γ n) i = 0 := ite_eq_right hb
      by_cases hc : i ∈ halo ω (greedy ω)
      · obtain ⟨_, u, hu, hadj⟩ := mem_halo.1 hc
        have huCb : u ∉ Cbar γ n := fun h => hb (mem_halo.2 ⟨hCb, u, h, hadj⟩)
        have hhi : hn γ n ≤ (i : ℕ) := by
          by_contra hlt
          obtain ⟨u', hu', hadj'⟩ := hlow i (not_le.1 hlt) hCb
          exact hb (mem_halo.2 ⟨hCb, u', hu', hadj'⟩)
        have hY : Under γ ω i := ⟨hC, hb, u, mem_D.2 ⟨hu, huCb⟩, adj_symm hadj⟩
        have e1 : haloInd ω (greedy ω) i = 1 := ite_eq_left hc
        rw [ite_eq_left hhi, ite_eq_left hY, e1, e2, sub_zero, abs_one]; linarith
      · have e1 : haloInd ω (greedy ω) i = 0 := ite_eq_right hc
        rw [e1, e2, sub_self, abs_zero]; linarith

open Classical in
/-- Per-vertex form of `eq:R-bound`: on the event `Good`, the contribution of the vertex
`i` to `R = |∂C_n| - A - B` is at most the indicator of "`i` is undercounted" plus the
indicator of `i ∈ D_n`. -/
theorem size_vertex_le {ω : Ω n} (hG : Good γ ω) (i : Fin n) :
    |haloInd ω (greedy ω) i
        - (if imax γ n ≤ (i : ℕ) ∧ (i : ℕ) < hn γ n then
            (if i ∉ greedy ω then (1 : ℝ) else 0) else 0)
        - (if hn γ n ≤ (i : ℕ) then 1 * haloInd ω (Cbar γ n) i else 0)| ≤
      (if hn γ n ≤ (i : ℕ) then (if Under γ ω i then (1 : ℝ) else 0) else 0)
        + (if i ∈ D γ ω then (1 : ℝ) else 0) := by
  have hle := imax_le_hn γ n
  by_cases hhi : hn γ n ≤ (i : ℕ)
  · have hnot : ¬(imax γ n ≤ (i : ℕ) ∧ (i : ℕ) < hn γ n) := fun h => by omega
    have := haloInd_diff_le hG i
    rw [ite_eq_left hhi] at this
    rw [ite_eq_right hnot, ite_eq_left hhi, ite_eq_left hhi, sub_zero, one_mul]
    exact this
  · have hd0 : (0 : ℝ) ≤ (if i ∈ D γ ω then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    obtain ⟨hsub, hlow⟩ := hG
    rw [ite_eq_right hhi, ite_eq_right hhi, sub_zero, zero_add]
    by_cases hC : i ∈ greedy ω
    · rw [haloInd_of_mem hC, ite_eq_right (not_not.2 hC)]
      simp only [ite_self, sub_zero, abs_zero]
      exact hd0
    · have hCb : i ∉ Cbar γ n := fun h => hC (hsub h)
      have him : imax γ n ≤ (i : ℕ) := not_lt.1 (mem_Cbar.not.1 hCb)
      obtain ⟨u, hu, hadj⟩ := hlow i (not_le.1 hhi) hCb
      have hc : i ∈ halo ω (greedy ω) := mem_halo.2 ⟨hC, u, hsub hu, hadj⟩
      have e1 : haloInd ω (greedy ω) i = 1 := ite_eq_left hc
      rw [e1, ite_eq_left ⟨him, not_le.1 hhi⟩, ite_eq_left hC, sub_self, abs_zero]
      exact hd0

/-- **`eq:R-bound`**: `|R| ≤ Y_n + |D_n|` on the event `Good` (hence almost surely). -/
theorem abs_Rterm_le {ω : Ω n} (hG : Good γ ω) :
    |Rterm γ ω| ≤ Yterm γ ω + ((D γ ω).card : ℝ) := by
  classical
  have hR : Rterm γ ω = ∑ i : Fin n, (haloInd ω (greedy ω) i
        - (if imax γ n ≤ (i : ℕ) ∧ (i : ℕ) < hn γ n then
            (if i ∉ greedy ω then (1 : ℝ) else 0) else 0)
        - (if hn γ n ≤ (i : ℕ) then 1 * haloInd ω (Cbar γ n) i else 0)) := by
    rw [Rterm, card_halo_eq_sum, Aterm, Bterm, haloSum, Low, Hi, Finset.sum_filter,
      Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hY : Yterm γ ω + ((D γ ω).card : ℝ) = ∑ i : Fin n,
      ((if hn γ n ≤ (i : ℕ) then (if Under γ ω i then (1 : ℝ) else 0) else 0)
        + (if i ∈ D γ ω then (1 : ℝ) else 0)) := by
    rw [Yterm, card_eq_sum_ind, Hi, Finset.sum_filter, Finset.sum_add_distrib]
  rw [hR, hY]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => size_vertex_le hG i)

/-- **`eq:Rw-bound`**: `|R^(w)| ≤ ∑_{j ∈ D_n} w_j + Y^(w)_n` on the event `Good` (hence
almost surely). -/
theorem abs_Rwterm_le {ω : Ω n} (hG : Good γ ω) :
    |Rwterm γ ω| ≤ Wt γ n (D γ ω) + Ywterm γ ω := by
  classical
  have hR : Rwterm γ ω = ∑ i : Fin n, wt γ n i *
      (haloInd ω (greedy ω) i - haloInd ω (Cbar γ n) i) := by
    rw [Rwterm, Wt_halo_eq_sum, Wt_halo_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hY : Wt γ n (D γ ω) + Ywterm γ ω = ∑ i : Fin n, wt γ n i *
      ((if hn γ n ≤ (i : ℕ) then (if Under γ ω i then (1 : ℝ) else 0) else 0)
        + (if i ∈ D γ ω then (1 : ℝ) else 0)) := by
    rw [Ywterm, Wt_eq_sum_ind, Hi, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hR, hY]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (wt_nonneg γ n i)]
  exact mul_le_mul_of_nonneg_left (haloInd_diff_le hG i) (wt_nonneg γ n i)

/-! ### Part 3: expectations and variances -/

/-- The expectation of an indicator is the probability of the event. -/
theorem integral_ind (ν : Measure (Ω n)) (P : Ω n → Prop) [DecidablePred P] :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂ν = ν.real {ω | P ω} := by
  have h : (fun ω => if P ω then (1 : ℝ) else 0) = Set.indicator {ω | P ω} 1 := by
    funext ω
    by_cases hω : P ω <;> simp [Set.indicator, hω]
  rw [h, integral_indicator_one (measurableSet_config _)]

/-- `E[∑_{j ∈ D_n} w_j] = ∑_j P[j ∈ D_n] w_j`. -/
theorem integral_Wt_D_eq_sum (γ : ℝ) (n : ℕ) :
    ∫ ω, Wt γ n (D γ ω) ∂(μ γ n) = ∑ j, (μ γ n).real {ω | j ∈ D γ ω} * wt γ n j := by
  simp_rw [Wt_eq_sum_ind]
  rw [integral_finsetSum _ fun i _ => integrable_config _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_ind, mul_comm]

open Classical in
/-- The union bound of the proofs of Theorems `thm:central-halo-size` and
`thm:central-halo-weight`, combined with `eq:greedy-independence`: for nonnegative
coefficients `c` and any index set `I`,
`E[∑_{i ∈ I} c_i 1[i undercounted]] ≤ ∑_j ∑_{i ∈ I, i ≠ j} c_i P[j ∈ D_n] p_ij`. -/
theorem integral_under_le (γ : ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (I : Finset (Fin n)) :
    ∫ ω, ∑ i ∈ I, c i * (if Under γ ω i then (1 : ℝ) else 0) ∂(μ γ n) ≤
      ∑ j, ∑ i ∈ I.erase j, c i * (μ γ n).real {ω | j ∈ D γ ω} * pr γ n i j := by
  have hT0 : ∀ (ω : Ω n) (i j : Fin n),
      (0 : ℝ) ≤ if j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j then (1 : ℝ) else 0 := fun ω i j => by
    split_ifs <;> norm_num
  have hpt : ∀ ω : Ω n, ∑ i ∈ I, c i * (if Under γ ω i then (1 : ℝ) else 0) ≤
      ∑ j, ∑ i ∈ I.erase j,
        c i * (if j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j then (1 : ℝ) else 0) := by
    intro ω
    have h1 : ∀ j : Fin n, ∑ i ∈ I.erase j,
          c i * (if j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j then (1 : ℝ) else 0)
        = ∑ i ∈ I, c i * (if j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j then (1 : ℝ) else 0) :=
      fun j => Finset.sum_erase _ (by
        rw [ite_eq_right fun h => h.2.1 (mem_D.1 h.1).1, mul_zero])
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hc i)
    split_ifs with hU
    · obtain ⟨hC, -, j, hj, hadj⟩ := hU
      have h1 : (if j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j then (1 : ℝ) else 0) = 1 :=
        ite_eq_left ⟨hj, hC, hadj⟩
      exact h1.symm.le.trans (Finset.single_le_sum
        (f := fun k => if k ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i k then (1 : ℝ) else 0)
        (fun k _ => hT0 ω i k) (Finset.mem_univ j))
    · exact Finset.sum_nonneg fun k _ => hT0 ω i k
  refine (integral_mono (integrable_config _ _) (integrable_config _ _) hpt).trans ?_
  rw [integral_finsetSum _ fun j _ => integrable_config _ _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_config _ _]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hc i)
  rw [integral_ind]
  exact greedy_independence γ (Finset.ne_of_mem_erase hi)

/-- Proof of Theorem `thm:central-halo-size`, the term `R`:
`E[Y_n] ≤ ∑_j P[j ∈ D_n] ∑_{i ≠ j} p_ij ≤ E[∑_{j ∈ D_n} w_j] = E[W(C_n)] - W(C̄_n)`. -/
theorem integral_Yterm_le (h2 : 2 < γ) (n : ℕ) :
    ∫ ω, Yterm γ ω ∂(μ γ n) ≤ EWn γ n - Wbar γ n := by
  classical
  rw [← integral_Wt_D h2 n, integral_Wt_D_eq_sum]
  have h := integral_under_le γ (fun _ : Fin n => (1 : ℝ)) (fun _ => zero_le_one) (Hi γ n)
  have e : (fun ω : Ω n => Yterm γ ω) =
      fun ω => ∑ i ∈ Hi γ n, (1 : ℝ) * (if Under γ ω i then (1 : ℝ) else 0) := by
    funext ω; simp only [Yterm, one_mul]
  rw [e]
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hS := S_pos (γ := γ) (by linarith) hn
  have key := halo_size_termR_double (Finset.univ : Finset (Fin n)) (Hi γ n) (pr γ n)
    (wt γ n) (fun j => (μ γ n).real {ω | j ∈ D γ ω}) (Ssum γ n) hS
    (fun j _ => wt_nonneg γ n j) (fun j _ => measureReal_nonneg)
    (fun j _ i _ => by unfold pr; exact min_le_left _ _)
    (fun j _ => by
      show _ ≤ ∑ i, wt γ n i
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => wt_nonneg γ n i))
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑_{i > h_n} w_i²`, as a sum over the vertices and as a sum over the paper indices. -/
theorem sum_Hi_sq (γ : ℝ) (n : ℕ) :
    ∑ i ∈ Hi γ n, wt γ n i ^ 2
      = ∑ i ∈ Finset.Ioc (hn γ n) n, (((n : ℝ) / i) ^ (1 / (γ - 1))) ^ 2 := by
  rw [Hi, Finset.sum_filter]
  simp only [wt]
  refine (Fin.sum_univ_eq_sum_range (fun i => if hn γ n ≤ i then
    (((n : ℝ) / ((i : ℝ) + 1)) ^ (1 / (γ - 1))) ^ 2 else 0) n).trans ?_
  rw [← Finset.sum_filter]
  have h1 : (Finset.range n).filter (fun i => hn γ n ≤ i) = Finset.Ico (hn γ n) n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have h2 : Finset.Ioc (hn γ n) n = Finset.Ico (hn γ n + 1) (n + 1) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [h1, h2, ← Finset.sum_Ico_add' (fun i : ℕ => (((n : ℝ) / i) ^ (1 / (γ - 1))) ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by push_cast; rfl

/-- Proof of Theorem `thm:central-halo-weight`, the correction `R^(w)`:
`E[Y^(w)_n] ≤ (1/S) (∑_{i > h_n} w_i²) E[∑_{j ∈ D_n} w_j]`. -/
theorem integral_Ywterm_le (h2 : 2 < γ) (n : ℕ) :
    ∫ ω, Ywterm γ ω ∂(μ γ n) ≤ AsymModel.Tsum γ n * (EWn γ n - Wbar γ n) := by
  classical
  rw [← integral_Wt_D h2 n, integral_Wt_D_eq_sum, AsymModel.Tsum, ← sum_Hi_sq]
  have h := integral_under_le γ (wt γ n) (wt_nonneg γ n) (Hi γ n)
  have e : (fun ω : Ω n => Ywterm γ ω) =
      fun ω => ∑ i ∈ Hi γ n, wt γ n i * (if Under γ ω i then (1 : ℝ) else 0) := by
    funext ω; simp only [Ywterm]
  rw [e]
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hS := S_pos (γ := γ) (by linarith) hn
  exact halo_weight_Yw_le (Finset.univ : Finset (Fin n)) (Hi γ n) (pr γ n) (wt γ n)
    (fun j => (μ γ n).real {ω | j ∈ D γ ω}) (Ssum γ n) hS
    (fun i _ => wt_nonneg γ n i) (fun j _ => wt_nonneg γ n j) (fun j _ => measureReal_nonneg)
    (fun j _ i _ => by unfold pr; exact min_le_left _ _)

/-- Proof of Theorem `thm:central-halo-size`, the term `R`:
`E|R| ≤ E|D_n| + E[Y_n] ≤ (E|C_n| - i_max) + (E[W(C_n)] - W(C̄_n))`. -/
theorem integral_abs_Rterm_le (h2 : 2 < γ) (hne : (Cbar γ n).Nonempty) :
    ∫ ω, |Rterm γ ω| ∂(μ γ n) ≤ (ECn γ n - imax γ n) + (EWn γ n - Wbar γ n) := by
  have h1 : ∫ ω, |Rterm γ ω| ∂(μ γ n) ≤ ∫ ω, Yterm γ ω + ((D γ ω).card : ℝ) ∂(μ γ n) :=
    integral_mono_ae (integrable_config _ _) (integrable_config _ _)
      ((ae_good h2 hne).mono fun ω hG => abs_Rterm_le hG)
  rw [integral_add (integrable_config _ _) (integrable_config _ _), integral_card_D h2 n] at h1
  linarith [integral_Yterm_le h2 n]

/-- Proof of Theorem `thm:central-halo-weight`, the correction `R^(w)`:
`E|R^(w)| ≤ E[∑_{j ∈ D_n} w_j] + E[Y^(w)_n]
  ≤ (E[W(C_n)] - W(C̄_n)) + T (E[W(C_n)] - W(C̄_n))`, `T = (1/S) ∑_{i > h_n} w_i²`. -/
theorem integral_abs_Rwterm_le (h2 : 2 < γ) (hne : (Cbar γ n).Nonempty) :
    ∫ ω, |Rwterm γ ω| ∂(μ γ n) ≤
      (EWn γ n - Wbar γ n) + AsymModel.Tsum γ n * (EWn γ n - Wbar γ n) := by
  have h1 : ∫ ω, |Rwterm γ ω| ∂(μ γ n) ≤ ∫ ω, Wt γ n (D γ ω) + Ywterm γ ω ∂(μ γ n) :=
    integral_mono_ae (integrable_config _ _) (integrable_config _ _)
      ((ae_good h2 hne).mono fun ω hG => abs_Rwterm_le hG)
  rw [integral_add (integrable_config _ _) (integrable_config _ _), integral_Wt_D h2 n] at h1
  linarith [integral_Ywterm_le h2 n]

/-- The term `A`: `0 ≤ A`. -/
theorem Aterm_nonneg (γ : ℝ) (ω : Ω n) : 0 ≤ Aterm γ ω :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- The term `A`: `A ≤ #{i : i_max < i ≤ h_n}` (`≤ h_n - i_max`, see `card_Low_le`). -/
theorem Aterm_le (γ : ℝ) (ω : Ω n) : Aterm γ ω ≤ ((Low γ n).card : ℝ) := by
  have h : Aterm γ ω ≤ ∑ _i ∈ Low γ n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
  simpa using h

theorem integral_abs_Aterm_le (γ : ℝ) (n : ℕ) :
    ∫ ω, |Aterm γ ω| ∂(μ γ n) ≤ ((Low γ n).card : ℝ) := by
  have h := integral_mono (μ := μ γ n) (integrable_config _ (fun ω : Ω n => |Aterm γ ω|))
    (integrable_const ((Low γ n).card : ℝ)) (fun ω => by
      show |Aterm γ ω| ≤ _
      rw [abs_of_nonneg (Aterm_nonneg γ ω)]; exact Aterm_le γ ω)
  simpa using h

/-- Proof of Theorem `thm:central-halo-size`, the term `B`, expectation: "a vertex
`i ≤ h_n` is adjacent to `C̄_n` with probability one, so
`E|∂C̄_n| = (h_n - i_max) + ∑_{i > h_n} p⁽⁰⁾_i = (h_n - i_max) + E[B]`". Here
`E|∂C̄_n| = φ(C̄_n)` (`integral_card_halo`) and `h_n - i_max` appears as the number of
vertices of paper index in `(i_max, h_n]` (they coincide when `h_n ≤ n`). -/
theorem phi_Cbar_eq (h2 : 2 < γ) (hne : (Cbar γ n).Nonempty) :
    phi γ n (Cbar γ n) = ((Low γ n).card : ℝ) + ∫ ω, Bterm γ ω ∂(μ γ n) := by
  obtain ⟨v, hv⟩ := hne
  have hn0 : 0 < n := v.pos
  have hu : (⟨0, hn0⟩ : Fin n) ∈ Cbar γ n :=
    mem_Cbar.2 (lt_of_le_of_lt (Nat.zero_le _) (mem_Cbar.1 hv))
  have hB : ∫ ω, Bterm γ ω ∂(μ γ n)
      = ∑ v ∈ Hi γ n, (1 : ℝ) * (1 - ∏ u ∈ Cbar γ n, (1 - pr γ n u v)) :=
    integral_haloSum_CL γ (fun _ => 1) (disjoint_Hi_Cbar γ n)
  rw [hB, phi, compl_Cbar_eq, Finset.sum_union (disjoint_Low_Hi γ n)]
  congr 1
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.prod_eq_zero hu (by
      rw [pr_eq_one_of_lt_hn h2 (u := ⟨0, hn0⟩) rfl (mem_Low.1 hi).2, sub_self])]
    simp
  · exact Finset.sum_congr rfl fun i _ => (one_mul _).symm

/-- Proof of Theorem `thm:central-halo-size`, the term `B`, concentration: "the indicators
in `B` are independent, hence `Var(B) = ∑ p (1 - p) ≤ E[B]`". -/
theorem variance_Bterm_le (γ : ℝ) (n : ℕ) :
    variance (fun ω : Ω n => Bterm γ ω) (μ γ n) ≤ ∫ ω, Bterm γ ω ∂(μ γ n) :=
  variance_haloSum_le_integral_CL γ (fun _ => ⟨zero_le_one, le_rfl⟩) (disjoint_Hi_Cbar γ n)

/-- Proof of Theorem `thm:central-halo-weight`, concentration of `W(∂C̄_n)`: "the terms with
`i ≤ h_n` are deterministic (their indicator equals one), so
`Var(W(∂C̄_n)) = ∑_{i > h_n} w_i² p (1 - p) ≤ w_{h_n+1} E[W(∂C̄_n)]`". -/
theorem variance_Wt_halo_Cbar_le (h2 : 2 < γ) (hne : (Cbar γ n).Nonempty) :
    variance (fun ω : Ω n => Wt γ n (halo ω (Cbar γ n))) (μ γ n)
      ≤ AsymModel.whn γ n * ∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n) := by
  obtain ⟨v, hv⟩ := hne
  have hn0 : 0 < n := v.pos
  have hu : (⟨0, hn0⟩ : Fin n) ∈ Cbar γ n :=
    mem_Cbar.2 (lt_of_le_of_lt (Nat.zero_le _) (mem_Cbar.1 hv))
  rw [variance_Wt_halo, integral_Wt_halo, Hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp0 := haloProb_nonneg (pe_mem_Icc γ n) (Cbar γ n) i
  have hp1 := haloProb_le_one (pe_mem_Icc γ n) (Cbar γ n) i
  rw [haloProb_pe] at hp0 hp1
  have hw0 := wt_nonneg γ n i
  have hwhn0 : 0 ≤ AsymModel.whn γ n := by unfold AsymModel.whn; positivity
  by_cases hhi : hn γ n ≤ (i : ℕ)
  · have hw : wt γ n i ≤ AsymModel.whn γ n := by
      unfold wt AsymModel.whn
      have hle : (hn γ n : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hhi
      refine Real.rpow_le_rpow (by positivity) ?_ (by have : 0 < γ - 1 := by linarith
                                                      positivity)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    generalize (1 - ∏ u ∈ Cbar γ n, (1 - pr γ n u i)) = p at hp0 hp1 ⊢
    calc wt γ n i ^ 2 * (p * (1 - p)) ≤ wt γ n i ^ 2 * p :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = wt γ n i * (wt γ n i * p) := by ring
      _ ≤ AsymModel.whn γ n * (wt γ n i * p) :=
          mul_le_mul_of_nonneg_right hw (mul_nonneg hw0 hp0)
  · rw [Finset.prod_eq_zero hu (by
      rw [pr_eq_one_of_lt_hn h2 (u := ⟨0, hn0⟩) rfl (not_le.1 hhi), sub_self])]
    have : 0 ≤ AsymModel.whn γ n * wt γ n i := mul_nonneg hwhn0 hw0
    simpa using this

/-! ### Part 4: the theorems -/

/-- **Theorem `thm:maincliquehalo`** on the family of spaces `(Ω n, μ γ n)`:
`E|∂C̄_n| ∼ W(C̄_n)`, the expectation being a genuine integral. -/
theorem maincliquehalo (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => ∫ ω, ((halo ω (Cbar γ n)).card : ℝ) ∂(μ γ n)) ~[atTop]
      (fun n => Wt γ n (Cbar γ n)) :=
  (AsymModel.maincliquehalo h2 h3).congr_left
    (Eventually.of_forall fun _ => (integral_card_halo γ _).symm)

/-- **Corollary `cor:certified-halo-weight`** on the family of spaces `(Ω n, μ γ n)`:
`E[W(∂C̄_n)] ∼ Γ(3-γ) S (W(C̄_n)/S)^(γ-2)
  ∼ Γ(3-γ) ((γ-1)/(γ-2))^(1-(γ-2)²/2) n^(1-(γ-2)²/2)`, the expectation being a genuine
integral. -/
theorem certified_halo_weight (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => ∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n)) ~[atTop]
        (fun n => Mval γ n (Cbar γ n)) ∧
      (fun n => Mval γ n (Cbar γ n)) ~[atTop]
        (fun n : ℕ => Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2)
          * (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) :=
  ⟨(AsymModel.certified_halo_weight h2 h3).1.congr_left
      (Eventually.of_forall fun _ => (integral_Wt_halo γ _).symm),
    (AsymModel.certified_halo_weight h2 h3).2⟩

/-- **Theorem `thm:central-halo-size`**, hypothesis-free, on the family of spaces
`(Ω n, μ γ n)`: for `2 < γ < 3`, with `∂C_n = halo ω (greedy ω)` the halo of the central
clique, `E|∂C_n| ∼ W(C̄_n) ∼ E[W(C_n)]` and `|∂C_n| / E|∂C_n| → 1` in probability. -/
theorem central_halo_size (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => ∫ ω, ((halo ω (greedy ω)).card : ℝ) ∂(μ γ n)) ~[atTop]
        (fun n => Wt γ n (Cbar γ n)) ∧
      (fun n => ∫ ω, ((halo ω (greedy ω)).card : ℝ) ∂(μ γ n)) ~[atTop] (fun n => EWn γ n) ∧
      TendstoInProb (fun n => μ γ n)
        (fun n (ω : Ω n) => ((halo ω (greedy ω)).card : ℝ)
          / ∫ ω', ((halo ω' (greedy ω')).card : ℝ) ∂(μ γ n)) 1 := by
  have hγ1 : 1 < γ := by linarith
  have hne := AsymModel.Cbar_eventually_nonempty h2 h3
  have hW := AsymModel.lemmaW_Cbar h2 h3
  have hWpos : ∀ᶠ n in atTop, 0 < Wt γ n (Cbar γ n) := by
    filter_upwards [hne] with n hn using W_pos hγ1 hn
  have hO := AsymHalo.npow_isBigO_W h2 hW
  -- the term `A`: `h_n - i_max = O(n^(3-γ)) = o(W(C̄_n))`
  have ha : (fun n => ((Low γ n).card : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (3 - γ)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (card_Low_le γ n).trans (le_abs_self _))).trans
      (AsymModel.hn_sub_imax_isBigO h2 h3)
  have ha_o : (fun n => ((Low γ n).card : ℝ)) =o[atTop] (fun n => Wt γ n (Cbar γ n)) :=
    ha.trans_isLittleO
      ((AsymHalo.npow_isLittleO (halo_size_termA_exponent h2).1).trans_isBigO hO)
  have hAabs : (fun n => ∫ ω, |Aterm γ ω| ∂(μ γ n)) =o[atTop]
      (fun n => Wt γ n (Cbar γ n)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact integral_abs_Aterm_le γ n)).trans_isLittleO ha_o
  have hEA : (fun n => ∫ ω, Aterm γ ω ∂(μ γ n)) =o[atTop] (fun n => Wt γ n (Cbar γ n)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
      exact norm_integral_le_integral_norm _)).trans_isLittleO hAabs
  -- the term `R`: `E|R| = O(n^((5-γ)/4)) = o(W(C̄_n))`
  obtain ⟨hEDo, hEDwo⟩ := AsymHalo.Dn_isBigO h2 (AsymModel.imax_isBigO h2 h3)
    (thm_clique_size h2 h3).2.1 (thm_clique_weight h2 h3).2.1
  have hRo : (fun n => ∫ ω, |Rterm γ ω| ∂(μ γ n)) =o[atTop] (fun n => Wt γ n (Cbar γ n)) := by
    have h1 : (fun n => ∫ ω, |Rterm γ ω| ∂(μ γ n)) =O[atTop]
        (fun n => (ECn γ n - imax γ n) + (EWn γ n - Wbar γ n)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hne] with n hn
      rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
      exact (integral_abs_Rterm_le h2 hn).trans (le_abs_self _)
    exact (h1.trans (hEDo.add hEDwo)).trans_isLittleO
      ((AsymHalo.npow_isLittleO (by linarith [(halo_size_termR_exponent h3).2,
        (halo_size_termR_exponent h3).1])).trans_isBigO hO)
  have hER : (fun n => ∫ ω, Rterm γ ω ∂(μ γ n)) =o[atTop] (fun n => Wt γ n (Cbar γ n)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
      exact norm_integral_le_integral_norm _)).trans_isLittleO hRo
  -- the term `B`: `E[B] = φ(C̄_n) - (h_n - i_max) ∼ W(C̄_n)`
  have hEBe : (fun n => ∫ ω, Bterm γ ω ∂(μ γ n)) ~[atTop] (fun n => Wt γ n (Cbar γ n)) := by
    have h := (AsymModel.maincliquehalo h2 h3).sub_isLittleO ha_o
    refine h.congr_left ?_
    filter_upwards [hne] with n hn
    simp only [Pi.sub_apply, phi_Cbar_eq h2 hn]; ring
  -- expectation of `|∂C_n|`
  have hdec : ∀ (n : ℕ) (ω : Ω n),
      ((halo ω (greedy ω)).card : ℝ) = Aterm γ ω + Bterm γ ω + Rterm γ ω := fun n ω => by
    unfold Rterm; ring
  have hEH : (fun n => ∫ ω, ((halo ω (greedy ω)).card : ℝ) ∂(μ γ n)) ~[atTop]
      (fun n => Wt γ n (Cbar γ n)) := by
    refine ((hEA.add_isEquivalent hEBe).add_isLittleO hER).congr_left
      (Eventually.of_forall fun n => ?_)
    have e : ∫ ω, ((halo ω (greedy ω)).card : ℝ) ∂(μ γ n)
        = ∫ ω, (Aterm γ ω + Bterm γ ω) + Rterm γ ω ∂(μ γ n) :=
      integral_congr_ae (ae_of_all _ (hdec n))
    show (∫ ω, Aterm γ ω ∂(μ γ n)) + (∫ ω, Bterm γ ω ∂(μ γ n)) + (∫ ω, Rterm γ ω ∂(μ γ n))
      = ∫ ω, ((halo ω (greedy ω)).card : ℝ) ∂(μ γ n)
    rw [e, integral_add (integrable_config _ _) (integrable_config _ _),
      integral_add (integrable_config _ _) (integrable_config _ _)]
  refine ⟨hEH, ?_, ?_⟩
  · have hWt : (fun n => Wt γ n (Cbar γ n)) = fun n => Wbar γ n :=
      funext fun n => Wt_Cbar h2 n
    refine hEH.trans ?_
    rw [hWt]
    exact (thm_clique_weight h2 h3).2.2.symm
  -- law of large numbers
  have hEBpos := hEBe.eventually_pos hWpos
  have hEBne : ∀ᶠ n in atTop, ∫ ω, Bterm γ ω ∂(μ γ n) ≠ 0 := hEBpos.mono fun n h => h.ne'
  have hEBtop : Tendsto (fun n => ∫ ω, Bterm γ ω ∂(μ γ n)) atTop atTop :=
    hEBe.symm.tendsto_atTop (AsymHalo.W_tendsto_atTop h2 h3 hW)
  have hvar : Tendsto (fun n => variance (fun ω : Ω n => Bterm γ ω) (μ γ n)
      / (∫ ω, Bterm γ ω ∂(μ γ n)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hEBtop) (Eventually.of_forall fun n => by
        have := variance_nonneg (fun ω : Ω n => Bterm γ ω) (μ γ n); positivity) ?_
    filter_upwards [hEBpos] with n hn
    rw [Function.comp_apply, div_le_iff₀ (by positivity)]
    calc variance (fun ω : Ω n => Bterm γ ω) (μ γ n) ≤ ∫ ω, Bterm γ ω ∂(μ γ n) :=
          variance_Bterm_le γ n
      _ = (∫ ω, Bterm γ ω ∂(μ γ n))⁻¹ * (∫ ω, Bterm γ ω ∂(μ γ n)) ^ 2 := by field_simp
  have hB1 := tendstoInProb_div_integral_of_variance (μ := fun n => μ γ n)
    (X := fun n (ω : Ω n) => Bterm γ ω) (fun n => memLp_config _ _ _) hEBne hvar
  have hB2 : TendstoInProb (fun n => μ γ n)
      (fun n (ω : Ω n) => Bterm γ ω / Wt γ n (Cbar γ n)) 1 :=
    hB1.div_of_ratio hEBne ((isEquivalent_iff_tendsto_one hEBne).1 hEBe.symm)
  have hA0 := tendstoInProb_zero_of_integral_abs (μ := fun n => μ γ n)
    (R := fun n (ω : Ω n) => Aterm γ ω) (s := fun n => Wt γ n (Cbar γ n))
    (fun n => integrable_config _ _) hWpos hAabs.tendsto_div_nhds_zero
  have hR0 := tendstoInProb_zero_of_integral_abs (μ := fun n => μ γ n)
    (R := fun n (ω : Ω n) => Rterm γ ω) (s := fun n => Wt γ n (Cbar γ n))
    (fun n => integrable_config _ _) hWpos hRo.tendsto_div_nhds_zero
  have hH : TendstoInProb (fun n => μ γ n)
      (fun n (ω : Ω n) => ((halo ω (greedy ω)).card : ℝ) / Wt γ n (Cbar γ n)) 1 :=
    ((hB2.add_one_zero hA0).add_one_zero hR0).congr
      (Eventually.of_forall fun n ω => by rw [hdec n ω]; ring)
  have hWne : ∀ᶠ n in atTop, Wt γ n (Cbar γ n) ≠ 0 := hWpos.mono fun n h => h.ne'
  exact hH.div_of_ratio hWne ((isEquivalent_iff_tendsto_one hWne).1 hEH)

/-- Proof of Theorem `thm:central-halo-weight`, concentration of `W(∂C̄_n)`:
`W(∂C̄_n) / E[W(∂C̄_n)] → 1` in probability (Chebyshev, with
`Var/E² ≤ w_{h_n+1}/E → 0`), on the family of spaces `(Ω n, μ γ n)`. -/
theorem certified_halo_weight_lln (h2 : 2 < γ) (h3 : γ < 3) :
    TendstoInProb (fun n => μ γ n)
      (fun n (ω : Ω n) => Wt γ n (halo ω (Cbar γ n))
        / ∫ ω', Wt γ n (halo ω' (Cbar γ n)) ∂(μ γ n)) 1 := by
  have hne := AsymModel.Cbar_eventually_nonempty h2 h3
  obtain ⟨hEWbM, hMc⟩ := certified_halo_weight h2 h3
  have hMpos : ∀ᶠ n in atTop, 0 < Mval γ n (Cbar γ n) := by
    filter_upwards [eventually_ge_atTop 1, hne] with n hn hCn
      using AsymHalo.Mval_pos h2 h3 hn hCn
  have hCpos : 0 < Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
  have hO : (fun n : ℕ => (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) =O[atTop]
      (fun n => Mval γ n (Cbar γ n)) := AsymHalo.npow_isBigO_of_equiv hCpos hMc
  have hEWbpos := hEWbM.eventually_pos hMpos
  obtain ⟨hv1, hv2⟩ := certified_halo_weight_var_exponent h2 h3
  have hwo : (fun n => AsymModel.whn γ n) =o[atTop]
      (fun n => ∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n)) :=
    (AsymModel.whn_isBigO h2 h3).trans_isLittleO
      (((AsymHalo.npow_isLittleO (by linarith)).trans_isBigO hO).trans_isBigO
        hEWbM.isBigO_symm)
  have hvar : Tendsto (fun n => variance (fun ω : Ω n => Wt γ n (halo ω (Cbar γ n))) (μ γ n)
      / (∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hwo.tendsto_div_nhds_zero (Eventually.of_forall fun n => by
        have := variance_nonneg (fun ω : Ω n => Wt γ n (halo ω (Cbar γ n))) (μ γ n)
        positivity) ?_
    filter_upwards [hEWbpos, hne] with n hn hCn
    rw [div_le_iff₀ (by positivity)]
    calc variance (fun ω : Ω n => Wt γ n (halo ω (Cbar γ n))) (μ γ n)
        ≤ AsymModel.whn γ n * ∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n) :=
          variance_Wt_halo_Cbar_le h2 hCn
      _ = AsymModel.whn γ n / (∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n))
            * (∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n)) ^ 2 := by field_simp
  exact tendstoInProb_div_integral_of_variance (μ := fun n => μ γ n)
    (X := fun n (ω : Ω n) => Wt γ n (halo ω (Cbar γ n))) (fun n => memLp_config _ _ _)
    (hEWbpos.mono fun n h => h.ne') hvar

/-- **Theorem `thm:central-halo-weight`**, hypothesis-free, on the family of spaces
`(Ω n, μ γ n)`: for `2 < γ < 3`, with `∂C_n = halo ω (greedy ω)` the halo of the central
clique, `E[W(∂C_n)] ∼ Γ(3-γ) ((γ-1)/(γ-2))^(1-(γ-2)²/2) n^(1-(γ-2)²/2)
  ∼ Γ(3-γ) S (W(C̄_n)/S)^(γ-2)` and `W(∂C_n) / E[W(∂C_n)] → 1` in probability. -/
theorem central_halo_weight (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => ∫ ω, Wt γ n (halo ω (greedy ω)) ∂(μ γ n)) ~[atTop]
        (fun n : ℕ => Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2)
          * (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) ∧
      (fun n => ∫ ω, Wt γ n (halo ω (greedy ω)) ∂(μ γ n)) ~[atTop]
        (fun n => Mval γ n (Cbar γ n)) ∧
      TendstoInProb (fun n => μ γ n)
        (fun n (ω : Ω n) => Wt γ n (halo ω (greedy ω))
          / ∫ ω', Wt γ n (halo ω' (greedy ω')) ∂(μ γ n)) 1 := by
  have hne := AsymModel.Cbar_eventually_nonempty h2 h3
  obtain ⟨hEWbM, hMc⟩ := certified_halo_weight h2 h3
  have hMpos : ∀ᶠ n in atTop, 0 < Mval γ n (Cbar γ n) := by
    filter_upwards [eventually_ge_atTop 1, hne] with n hn hCn
      using AsymHalo.Mval_pos h2 h3 hn hCn
  have hMne : ∀ᶠ n in atTop, Mval γ n (Cbar γ n) ≠ 0 := hMpos.mono fun n h => h.ne'
  have hCpos : 0 < Real.Gamma (3 - γ) * ((γ - 1) / (γ - 2)) ^ (1 - (γ - 2) ^ 2 / 2) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)
  have hO : (fun n : ℕ => (n : ℝ) ^ (1 - (γ - 2) ^ 2 / 2)) =O[atTop]
      (fun n => Mval γ n (Cbar γ n)) := AsymHalo.npow_isBigO_of_equiv hCpos hMc
  -- the correction `R^(w)`: `E|R^(w)| = o(M)`
  obtain ⟨-, hEDwo⟩ := AsymHalo.Dn_isBigO h2 (AsymModel.imax_isBigO h2 h3)
    (ED := fun n => √(imax γ n : ℝ)) (isBigO_refl _ _) (thm_clique_weight h2 h3).2.1
  obtain ⟨hs1, hs2⟩ := central_halo_size_exponent h2 h3
  obtain ⟨hw1, hw2⟩ := central_halo_weight_exponent h2 h3
  have hRwo : (fun n => ∫ ω, |Rwterm γ ω| ∂(μ γ n)) =o[atTop]
      (fun n => Mval γ n (Cbar γ n)) := by
    have h1 : (fun n => ∫ ω, |Rwterm γ ω| ∂(μ γ n)) =O[atTop]
        (fun n => (EWn γ n - Wbar γ n) + AsymModel.Tsum γ n * (EWn γ n - Wbar γ n)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hne] with n hn
      rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
      exact (integral_abs_Rwterm_le h2 hn).trans (le_abs_self _)
    have hD : (fun n => EWn γ n - Wbar γ n) =o[atTop] (fun n => Mval γ n (Cbar γ n)) :=
      hEDwo.trans_isLittleO ((AsymHalo.npow_isLittleO (by linarith)).trans_isBigO hO)
    have hTD : (fun n => AsymModel.Tsum γ n * (EWn γ n - Wbar γ n)) =o[atTop]
        (fun n => Mval γ n (Cbar γ n)) :=
      (AsymHalo.npow_mul_isBigO (AsymModel.Tsum_isBigO h2 h3) hEDwo).trans_isLittleO
        ((AsymHalo.npow_isLittleO (by linarith)).trans_isBigO hO)
    exact h1.trans_isLittleO (hD.add hTD)
  have hERw : (fun n => ∫ ω, Rwterm γ ω ∂(μ γ n)) =o[atTop]
      (fun n => Mval γ n (Cbar γ n)) :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun n => by
      rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
      exact norm_integral_le_integral_norm _)).trans_isLittleO hRwo
  -- expectation of `W(∂C_n)`
  have hdec : ∀ (n : ℕ) (ω : Ω n), Wt γ n (halo ω (greedy ω))
      = Wt γ n (halo ω (Cbar γ n)) + Rwterm γ ω := fun n ω => by unfold Rwterm; ring
  have hEH : (fun n => ∫ ω, Wt γ n (halo ω (greedy ω)) ∂(μ γ n)) ~[atTop]
      (fun n => Mval γ n (Cbar γ n)) := by
    refine (hEWbM.add_isLittleO hERw).congr_left (Eventually.of_forall fun n => ?_)
    have e : ∫ ω, Wt γ n (halo ω (greedy ω)) ∂(μ γ n)
        = ∫ ω, Wt γ n (halo ω (Cbar γ n)) + Rwterm γ ω ∂(μ γ n) :=
      integral_congr_ae (ae_of_all _ (hdec n))
    show (∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n)) + (∫ ω, Rwterm γ ω ∂(μ γ n))
      = ∫ ω, Wt γ n (halo ω (greedy ω)) ∂(μ γ n)
    rw [e, integral_add (integrable_config _ _) (integrable_config _ _)]
  refine ⟨hEH.trans hMc, hEH, ?_⟩
  -- law of large numbers
  have hEWbne : ∀ᶠ n in atTop, ∫ ω, Wt γ n (halo ω (Cbar γ n)) ∂(μ γ n) ≠ 0 :=
    (hEWbM.eventually_pos hMpos).mono fun n h => h.ne'
  have hWbM : TendstoInProb (fun n => μ γ n)
      (fun n (ω : Ω n) => Wt γ n (halo ω (Cbar γ n)) / Mval γ n (Cbar γ n)) 1 :=
    (certified_halo_weight_lln h2 h3).div_of_ratio hEWbne
      ((isEquivalent_iff_tendsto_one hEWbne).1 hEWbM.symm)
  have hR0 := tendstoInProb_zero_of_integral_abs (μ := fun n => μ γ n)
    (R := fun n (ω : Ω n) => Rwterm γ ω) (s := fun n => Mval γ n (Cbar γ n))
    (fun n => integrable_config _ _) hMpos hRwo.tendsto_div_nhds_zero
  have hH : TendstoInProb (fun n => μ γ n)
      (fun n (ω : Ω n) => Wt γ n (halo ω (greedy ω)) / Mval γ n (Cbar γ n)) 1 :=
    (hWbM.add_one_zero hR0).congr
      (Eventually.of_forall fun n ω => by rw [hdec n ω]; ring)
  exact hH.div_of_ratio hMne ((isEquivalent_iff_tendsto_one hMne).1 hEH)

/-- Law of large numbers for the halo of the certified clique (the Chebyshev step behind
Theorem `thm:maincliquehalo` and the term `B` of Theorem `thm:central-halo-size`):
`|∂C̄_n| / E|∂C̄_n| → 1` in probability, on the family of spaces `(Ω n, μ γ n)`. -/
theorem maincliquehalo_lln (h2 : 2 < γ) (h3 : γ < 3) :
    TendstoInProb (fun n => μ γ n)
      (fun n (ω : Ω n) => ((halo ω (Cbar γ n)).card : ℝ)
        / ∫ ω', ((halo ω' (Cbar γ n)).card : ℝ) ∂(μ γ n)) 1 := by
  have hne := AsymModel.Cbar_eventually_nonempty h2 h3
  have hW := AsymModel.lemmaW_Cbar h2 h3
  have hWpos : ∀ᶠ n in atTop, 0 < Wt γ n (Cbar γ n) := by
    filter_upwards [hne] with n hn using W_pos (by linarith) hn
  have hE := maincliquehalo h2 h3
  have hEpos := hE.eventually_pos hWpos
  have hEtop : Tendsto (fun n => ∫ ω, ((halo ω (Cbar γ n)).card : ℝ) ∂(μ γ n)) atTop atTop :=
    hE.symm.tendsto_atTop (AsymHalo.W_tendsto_atTop h2 h3 hW)
  have hvar : Tendsto (fun n => variance (fun ω : Ω n => ((halo ω (Cbar γ n)).card : ℝ)) (μ γ n)
      / (∫ ω, ((halo ω (Cbar γ n)).card : ℝ) ∂(μ γ n)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hEtop) (Eventually.of_forall fun n => by
        have := variance_nonneg (fun ω : Ω n => ((halo ω (Cbar γ n)).card : ℝ)) (μ γ n)
        positivity) ?_
    filter_upwards [hEpos] with n hn
    rw [Function.comp_apply, div_le_iff₀ (by positivity)]
    calc variance (fun ω : Ω n => ((halo ω (Cbar γ n)).card : ℝ)) (μ γ n)
        ≤ ∫ ω, ((halo ω (Cbar γ n)).card : ℝ) ∂(μ γ n) := by
          rw [integral_card_halo]; exact variance_card_halo_le γ _
      _ = (∫ ω, ((halo ω (Cbar γ n)).card : ℝ) ∂(μ γ n))⁻¹
            * (∫ ω, ((halo ω (Cbar γ n)).card : ℝ) ∂(μ γ n)) ^ 2 := by field_simp
  exact tendstoInProb_div_integral_of_variance (μ := fun n => μ γ n)
    (X := fun n (ω : Ω n) => ((halo ω (Cbar γ n)).card : ℝ)) (fun n => memLp_config _ _ _)
    (hEpos.mono fun n h => h.ne') hvar


end CentralHaloProb

end ChungLuShells
