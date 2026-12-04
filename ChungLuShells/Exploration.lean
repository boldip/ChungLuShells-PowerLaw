/-
Copyright (c) 2026. Released under the Apache 2.0 license (see LICENSE).

# The breadth-first exploration of the Chung-Lu graph and the one-step bound

This file formalizes the probabilistic core of Theorem `thm:main-shells-martingale` (Parts 2
and 3 of its proof) on the concrete Chung-Lu probability space of `CLModel.lean`.

* Part 1 (`section Shells`): the shells `V(k)` (`shell`), the balls `B(k)` (`ball`) and the
  inner balls `B(k-1)` (`inner`, with `B(-1) = ∅`) of the breadth-first exploration started at
  a seed `X₀`, with their elementary properties.
* Part 2 (`section Deferred`): the principle of deferred decisions. The history up to step `k`
  (`hist`, the tuple of the layers `V(0), …, V(k)`) depends only on the edges with an endpoint
  in `B(k-1)` (`dependsOn_histEvent`); on a history event, `V(k+1)` is the set of the vertices
  outside `B(k)` adjacent to `V(k)`, so that `W_{k+1}` and `|V(k+1)|` are weighted halo sums
  (`sum_shell_succ_eq`) of conditionally independent indicators (`iIndepFun_cond_shell`), with
  the conditional means of `eqn:conditional-means` (`integral_cond_haloSum`, `condMean_wt`,
  `condMean_one`), and the conditional Chernoff bound applies (`cond_chernoff_shell`).
* Part 3 (`section OneStep`): the good events `Ω_k` (`Good`) and the one-step bound
  `eqn:good-event-bound` (`one_step`), in a conditional form whose hypotheses are the
  deterministic requirements for a given `n` and `k`.

The hypothesis-free asymptotic theorems are in `ExplorationFinal.lean`.
-/
import Mathlib
import ChungLuShells.CLModel
import ChungLuShells.Chernoff
import ChungLuShells.MartingaleSteps

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ChungLuShells

namespace Exploration

open CLModel HaloAssembly

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## Part 1: shells, balls -/

section Shells

/-- The edges with an endpoint in `X`: the edges exposed when the neighbourhoods of the
vertices of `X` are explored. -/
def touch (X : Finset (Fin n)) : Set (Edge n) := {e | ∃ u ∈ X, u ∈ e}

theorem touch_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) : touch X ⊆ touch Y :=
  fun _ ⟨u, hu, he⟩ => ⟨u, h hu, he⟩

theorem boundaryEdges_subset_touch (X : Finset (Fin n)) : boundaryEdges X ⊆ touch X := by
  rintro e ⟨u, hu, v, -, rfl⟩
  exact ⟨u, hu, Sym2.mem_mk_left u v⟩

/-- The ball `B(k) = V(0) ∪ … ∪ V(k)` of the breadth-first exploration of the configuration
`ω` started at the seed `X₀` (paper, Section `sec:main-shell-structure`). -/
def ball (ω : Ω n) (X₀ : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => X₀
  | k + 1 => ball ω X₀ k ∪ halo ω (ball ω X₀ k)

/-- The shell `V(k)`: `V(0) = X₀` and `V(k+1) = ∂B(k)`. -/
def shell (ω : Ω n) (X₀ : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => X₀
  | k + 1 => halo ω (ball ω X₀ k)

/-- The inner ball `B(k-1)`, with the convention `B(-1) = ∅` of the paper. -/
def inner (ω : Ω n) (X₀ : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 => ball ω X₀ k

variable (ω : Ω n) (X₀ : Finset (Fin n))

@[simp] theorem ball_zero : ball ω X₀ 0 = X₀ := rfl

theorem ball_succ (k : ℕ) : ball ω X₀ (k + 1) = ball ω X₀ k ∪ halo ω (ball ω X₀ k) := rfl

@[simp] theorem shell_zero : shell ω X₀ 0 = X₀ := rfl

theorem shell_succ (k : ℕ) : shell ω X₀ (k + 1) = halo ω (ball ω X₀ k) := rfl

@[simp] theorem inner_zero : inner ω X₀ 0 = ∅ := rfl

theorem inner_succ (k : ℕ) : inner ω X₀ (k + 1) = ball ω X₀ k := rfl

/-- `B(k) = B(k-1) ∪ V(k)`. -/
theorem ball_eq (k : ℕ) : ball ω X₀ k = inner ω X₀ k ∪ shell ω X₀ k := by
  cases k with
  | zero => simp
  | succ k => rfl

/-- `V(k)` is disjoint from `B(k-1)`. -/
theorem disjoint_inner_shell (k : ℕ) : Disjoint (inner ω X₀ k) (shell ω X₀ k) := by
  cases k with
  | zero => simp
  | succ k => exact (disjoint_halo ω _).symm

theorem inner_subset_ball (k : ℕ) : inner ω X₀ k ⊆ ball ω X₀ k := by
  rw [ball_eq]; exact subset_union_left

theorem shell_subset_ball (k : ℕ) : shell ω X₀ k ⊆ ball ω X₀ k := by
  rw [ball_eq]; exact subset_union_right

theorem ball_mono {j k : ℕ} (h : j ≤ k) : ball ω X₀ j ⊆ ball ω X₀ k := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

theorem ball_subset_inner {j k : ℕ} (h : j < k) : ball ω X₀ j ⊆ inner ω X₀ k := by
  cases k with
  | zero => omega
  | succ k => exact ball_mono ω X₀ (by omega)

/-- `B(k-1) = ⋃_{j<k} V(j)`. -/
theorem inner_eq_biUnion (k : ℕ) : inner ω X₀ k = (range k).biUnion (shell ω X₀) := by
  induction k with
  | zero => simp
  | succ k ih => rw [inner_succ, ball_eq, ih, range_add_one, biUnion_insert, union_comm]

/-- `B(k) = ⋃_{j≤k} V(j)`. -/
theorem ball_eq_biUnion (k : ℕ) : ball ω X₀ k = (range (k + 1)).biUnion (shell ω X₀) :=
  inner_eq_biUnion ω X₀ (k + 1)

/-- The shells are pairwise disjoint. -/
theorem disjoint_shell {j k : ℕ} (h : j ≠ k) : Disjoint (shell ω X₀ j) (shell ω X₀ k) := by
  wlog hjk : j < k generalizing j k
  · exact (this (Ne.symm h) (by omega)).symm
  exact ((disjoint_inner_shell ω X₀ k).mono_left
    ((shell_subset_ball ω X₀ j).trans (ball_subset_inner ω X₀ hjk)))

/-- A sum over `B(k-1)` is the sum over the shells `V(j)`, `j < k`. -/
theorem sum_inner (f : Fin n → ℝ) (k : ℕ) :
    ∑ v ∈ inner ω X₀ k, f v = ∑ j ∈ range k, ∑ v ∈ shell ω X₀ j, f v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [inner_succ, ball_eq, sum_union (disjoint_inner_shell ω X₀ k), ih, sum_range_succ]

/-- `|B(k-1)| = ∑_{j<k} |V(j)|`. -/
theorem card_inner (k : ℕ) :
    ((inner ω X₀ k).card : ℝ) = ∑ j ∈ range k, ((shell ω X₀ j).card : ℝ) := by
  have := sum_inner ω X₀ (fun _ => (1 : ℝ)) k
  simpa using this

/-- `|B(K)| = |X₀| + ∑_{k<K} |V(k+1)|`. -/
theorem card_ball (K : ℕ) :
    ((ball ω X₀ K).card : ℝ) = X₀.card + ∑ k ∈ range K, ((shell ω X₀ (k + 1)).card : ℝ) := by
  have h := card_inner ω X₀ (K + 1)
  rw [inner_succ, sum_range_succ'] at h
  rw [h, shell_zero, add_comm]

/-- `W(B(k-1)) = ∑_{j<k} W(V(j))`. -/
theorem Wt_inner (γ : ℝ) (k : ℕ) :
    Wt γ n (inner ω X₀ k) = ∑ j ∈ range k, Wt γ n (shell ω X₀ j) :=
  sum_inner ω X₀ (wt γ n) k

variable {ω X₀}

/-- A vertex outside `B(k)` is adjacent to `B(k)` if and only if it is adjacent to `V(k)`
("`v ∈ V(k+1)` if and only if `v` is adjacent to `V(k)`", Part 2 of the proof of
`thm:main-shells-martingale`). -/
theorem mem_halo_ball_iff {k : ℕ} {v : Fin n} (hv : v ∉ ball ω X₀ k) :
    v ∈ halo ω (ball ω X₀ k) ↔ v ∈ halo ω (shell ω X₀ k) := by
  have hvs : v ∉ shell ω X₀ k := fun h => hv (shell_subset_ball ω X₀ k h)
  simp only [mem_halo, hv, hvs, not_false_eq_true, true_and]
  constructor
  · rintro ⟨u, hu, hadj⟩
    rw [ball_eq, mem_union] at hu
    rcases hu with hu | hu
    · exfalso
      cases k with
      | zero => simp at hu
      | succ k =>
        have hvk : v ∉ ball ω X₀ k := fun h => hv (ball_mono ω X₀ (Nat.le_succ k) h)
        exact hv (by
          rw [ball_succ]
          exact mem_union_right _ (mem_halo.2 ⟨hvk, u, hu, hadj⟩))
    · exact ⟨u, hu, hadj⟩
  · rintro ⟨u, hu, hadj⟩
    exact ⟨u, shell_subset_ball ω X₀ k hu, hadj⟩

/-- `V(k+1)` is the set of the vertices outside `B(k)` adjacent to `V(k)`. -/
theorem mem_shell_succ {k : ℕ} {v : Fin n} :
    v ∈ shell ω X₀ (k + 1) ↔ v ∉ ball ω X₀ k ∧ ∃ u ∈ shell ω X₀ k, adj ω u v := by
  rw [shell_succ]
  constructor
  · intro h
    have hv := (mem_halo.1 h).1
    exact ⟨hv, (mem_halo.1 ((mem_halo_ball_iff hv).1 h)).2⟩
  · rintro ⟨hv, hu⟩
    exact (mem_halo_ball_iff hv).2
      (mem_halo.2 ⟨fun h => hv (shell_subset_ball ω X₀ k h), hu⟩)

end Shells

/-! ## Part 2: deferred decisions -/

section Deferred

/-- If two configurations agree on the edges with an endpoint in `B(k-1)` (computed in the
first one), they have the same balls and the same shells up to index `k`. -/
theorem ball_shell_congr {x y : Ω n} {X₀ : Finset (Fin n)} {k : ℕ}
    (h : ∀ e ∈ touch (inner x X₀ k), x e = y e) :
    ∀ j ≤ k, ball y X₀ j = ball x X₀ j ∧ shell y X₀ j = shell x X₀ j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨hb, -⟩ := ih (by omega)
    have hh : halo y (ball x X₀ j) = halo x (ball x X₀ j) :=
      dependsOn_halo (ball x X₀ j) fun e he =>
        (h e (touch_mono (ball_subset_inner x X₀ (by omega))
          (boundaryEdges_subset_touch _ he))).symm
    simp only [ball_succ, shell_succ, hb, hh, and_self]

/-- The history of the exploration up to step `k`: the tuple of the layers `V(0), …, V(k)`. -/
def hist (ω : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) : Fin (k + 1) → Finset (Fin n) :=
  fun j => shell ω X₀ j

/-- The history event "the layers `V(0), …, V(k)` are those of `ω₀`": an atom of the
exploration filtration, coarsened to the information that the proof uses. -/
def histEvent (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) : Set (Ω n) :=
  {ω | ∀ j ≤ k, shell ω X₀ j = shell ω₀ X₀ j}

theorem hist_preimage (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) :
    (fun ω => hist ω X₀ k) ⁻¹' {hist ω₀ X₀ k} = histEvent ω₀ X₀ k := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, histEvent, Set.mem_ofPred_eq]
  constructor
  · intro h j hj
    exact congrFun h ⟨j, by omega⟩
  · intro h
    funext j
    exact h j (Nat.le_of_lt_succ j.2)

theorem mem_histEvent_self (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) :
    ω₀ ∈ histEvent ω₀ X₀ k := fun _ _ => rfl

variable {ω ω₀ : Ω n} {X₀ : Finset (Fin n)} {k : ℕ}

theorem inner_eq_of_mem (h : ω ∈ histEvent ω₀ X₀ k) : inner ω X₀ k = inner ω₀ X₀ k := by
  rw [inner_eq_biUnion, inner_eq_biUnion]
  exact biUnion_congr rfl fun j hj => h j (by have := mem_range.1 hj; omega)

theorem ball_eq_of_mem (h : ω ∈ histEvent ω₀ X₀ k) : ball ω X₀ k = ball ω₀ X₀ k := by
  rw [ball_eq, ball_eq, inner_eq_of_mem h, h k le_rfl]

/-- Deferred decisions, first half: the history event depends only on the edges with an
endpoint in `B(k-1)` ("each atom of the conditioning ... constrains only pairs meeting
`A = B(k-1)`", Part 2 of the proof of `thm:main-shells-martingale`). -/
theorem dependsOn_histEvent (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) :
    DependsOn (fun ω => ω ∈ histEvent ω₀ X₀ k) (touch (inner ω₀ X₀ k)) := by
  have key : ∀ x y : Ω n, (∀ e ∈ touch (inner ω₀ X₀ k), x e = y e) →
      x ∈ histEvent ω₀ X₀ k → y ∈ histEvent ω₀ X₀ k := by
    intro x y hxy hx j hj
    have := ball_shell_congr (x := x) (y := y) (X₀ := X₀) (k := k)
      (by rw [inner_eq_of_mem hx]; exact hxy) j hj
    rw [this.2]
    exact hx j hj
  intro x y hxy
  exact propext ⟨key x y hxy, key y x fun e he => (hxy e he).symm⟩

/-- Deferred decisions, second half: on the history event, a sum over `V(k+1)` is a weighted
halo sum of the (fixed) frontier `V(k)` over the (fixed) complement of `B(k)`:
`∑_{v ∈ V(k+1)} c_v = ∑_{v ∉ B(k)} c_v 1[v ∈ ∂V(k)]`. -/
theorem sum_shell_succ_eq (h : ω ∈ histEvent ω₀ X₀ k) (c : Fin n → ℝ) :
    ∑ v ∈ shell ω X₀ (k + 1), c v = haloSum c (ball ω₀ X₀ k)ᶜ (shell ω₀ X₀ k) ω := by
  have hb := ball_eq_of_mem h
  rw [shell_succ, sum_halo_eq, hb]
  unfold haloSum
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ∉ ball ω X₀ k := by rw [hb]; simpa using hv
  have key := mem_halo_ball_iff hv'
  rw [hb, h k le_rfl] at key
  simp only [haloInd, key]

/-- The edges joining a vertex `v ∉ B(k)` to the frontier `V(k)` are unexplored: they have no
endpoint in `B(k-1)`. -/
theorem disjoint_touch_cut {v : Fin n} (hv : v ∉ ball ω₀ X₀ k) :
    Disjoint (touch (inner ω₀ X₀ k)) (cut (shell ω₀ X₀ k) v) := by
  rw [Set.disjoint_left]
  rintro e ⟨a, ha, hae⟩ ⟨-, u, hu, rfl⟩
  rcases Sym2.mem_iff.1 hae with rfl | rfl
  · exact Finset.disjoint_left.1 (disjoint_inner_shell ω₀ X₀ k) ha hu
  · exact hv (inner_subset_ball ω₀ X₀ k ha)

/-- Conditionally on the history, the indicators `I_v = 1[v ∈ V(k+1)]`, `v ∉ B(k)`, are
independent (Part 2 of the proof of `thm:main-shells-martingale`); here in the weighted form
`c_v I_v`, with `I_v` written as the indicator of `v ∈ ∂V(k)` for the frontier of the
history. -/
theorem iIndepFun_cond_shell (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) (c : Fin n → ℝ)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) :
    iIndepFun (fun (v : {v // v ∉ ball ω₀ X₀ k}) (ω : Ω n) =>
        c v * haloInd ω (shell ω₀ X₀ k) v) ((μ γ n)[|histEvent ω₀ X₀ k]) :=
  iIndepFun_cond_of_dependsOn (pe γ n) (dependsOn_histEvent ω₀ X₀ k)
    (B := fun v => cut (shell ω₀ X₀ k) v)
    (fun v => (dependsOn_haloInd _ (v : Fin n)).comp' fun x => c v * x)
    (fun _ _ hne => disjoint_cut _ (fun h => hne (Subtype.ext h)))
    (fun v => disjoint_touch_cut v.2) hE0

/-- The conditional mean of `∑_{v ∈ V(k+1)} c_v` given the history of `ω₀`:
`∑_{v ∉ B(k)} c_v (1 - ∏_{u ∈ V(k)} (1 - p_uv))`. -/
noncomputable def condMean (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) (c : Fin n → ℝ) :
    ℝ :=
  ∑ v ∈ (ball ω₀ X₀ k)ᶜ, c v * (1 - ∏ u ∈ shell ω₀ X₀ k, (1 - pr γ n u v))

/-- Conditionally on the history, the indicators keep their success probabilities
`q_v = 1 - ∏_{u ∈ V(k)} (1 - p_uv)`: the conditional mean of the weighted halo sum. -/
theorem integral_cond_haloSum (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ)
    (c : Fin n → ℝ) (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) :
    ∫ ω, haloSum c (ball ω₀ X₀ k)ᶜ (shell ω₀ X₀ k) ω ∂((μ γ n)[|histEvent ω₀ X₀ k])
      = condMean γ ω₀ X₀ k c := by
  unfold haloSum condMean
  rw [integral_finsetSum _ fun v _ => Integrable.of_finite]
  refine sum_congr rfl fun v hv => ?_
  have hv' : v ∉ ball ω₀ X₀ k := by simpa using hv
  refine (integral_cond_of_dependsOn (pe γ n) (f := fun ω => c v * haloInd ω (shell ω₀ X₀ k) v)
    (dependsOn_histEvent ω₀ X₀ k)
    ((dependsOn_haloInd _ v).comp' fun x => c v * x) (disjoint_touch_cut hv') hE0).trans ?_
  rw [integral_const_mul,
    integral_haloInd (pe_mem_Icc γ n) (fun h => hv' (shell_subset_ball ω₀ X₀ k h))]
  rfl

/-- A sum over the complement of `V(k)` splits into the sum over the complement of `B(k)` and
the sum over `B(k-1)`. -/
theorem sum_compl_shell (ω : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) (f : Fin n → ℝ) :
    ∑ v ∈ (shell ω X₀ k)ᶜ, f v
      = ∑ v ∈ (ball ω X₀ k)ᶜ, f v + ∑ v ∈ inner ω X₀ k, f v := by
  have hd : Disjoint (ball ω X₀ k)ᶜ (inner ω X₀ k) :=
    disjoint_compl_left.mono_right (inner_subset_ball ω X₀ k)
  rw [← sum_union hd]
  congr 1
  ext v
  have hdv : v ∈ inner ω X₀ k → v ∉ shell ω X₀ k := fun h1 =>
    Finset.disjoint_left.1 (disjoint_inner_shell ω X₀ k) h1
  simp only [mem_compl, mem_union, ball_eq, not_or]
  tauto

/-- The correction `R_k = ∑_{v ∈ B(k-1)} w_v (1 - ∏_{u ∈ V(k)} (1 - p_uv))` of
`eqn:conditional-means`. -/
noncomputable def Rcorr (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ v ∈ inner ω₀ X₀ k, c v * (1 - ∏ u ∈ shell ω₀ X₀ k, (1 - pr γ n u v))

theorem haloProbCL_mem (γ : ℝ) (X : Finset (Fin n)) (v : Fin n) :
    0 ≤ 1 - ∏ u ∈ X, (1 - pr γ n u v) ∧ 1 - ∏ u ∈ X, (1 - pr γ n u v) ≤ 1 :=
  ⟨haloProb_nonneg (pe_mem_Icc γ n) X v, haloProb_le_one (pe_mem_Icc γ n) X v⟩

/-- `0 ≤ R_k ≤ ∑_{v ∈ B(k-1)} c_v` (for nonnegative coefficients). -/
theorem Rcorr_mem (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) {c : Fin n → ℝ}
    (hc : ∀ v, 0 ≤ c v) :
    0 ≤ Rcorr γ ω₀ X₀ k c ∧ Rcorr γ ω₀ X₀ k c ≤ ∑ v ∈ inner ω₀ X₀ k, c v := by
  constructor
  · exact sum_nonneg fun v _ => mul_nonneg (hc v) (haloProbCL_mem γ _ v).1
  · exact sum_le_sum fun v _ =>
      mul_le_of_le_one_right (hc v) (haloProbCL_mem γ _ v).2

/-- `eqn:conditional-means`, first identity: `E[W_{k+1} | F_k] = H(V(k)) - R_k`. -/
theorem condMean_wt (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) :
    condMean γ ω₀ X₀ k (wt γ n) = Hw γ n (shell ω₀ X₀ k) - Rcorr γ ω₀ X₀ k (wt γ n) := by
  unfold condMean Rcorr Hw
  rw [sum_compl_shell ω₀ X₀ k]
  ring

/-- `eqn:conditional-means`, second identity: `E[|V(k+1)| | F_k] = φ(V(k)) - R'_k`. -/
theorem condMean_one (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) :
    condMean γ ω₀ X₀ k (fun _ => 1)
      = phi γ n (shell ω₀ X₀ k) - Rcorr γ ω₀ X₀ k (fun _ => 1) := by
  unfold condMean Rcorr phi
  rw [sum_compl_shell ω₀ X₀ k]
  simp

theorem condMean_nonneg (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) {c : Fin n → ℝ}
    (hc : ∀ v, 0 ≤ c v) : 0 ≤ condMean γ ω₀ X₀ k c :=
  sum_nonneg fun v _ => mul_nonneg (hc v) (haloProbCL_mem γ _ v).1

/-- The conditional Chernoff bound `eqn:chernoff` for one exploration step: conditionally on
the history of `ω₀`, the sum `Z = ∑_{v ∈ V(k+1)} c_v` (with `0 ≤ c_v ≤ b`) deviates from its
conditional mean `m` by more than `ε m` with probability at most `2 exp (-ε² m / (3 b))`.
With `c = w` and `b = w_max` this is the bound for `W_{k+1}`; with `c = 1` and `b = 1` the
one for `|V(k+1)|`. -/
theorem cond_chernoff_shell (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) {c : Fin n → ℝ}
    {b ε : ℝ} (hb : 0 < b) (hc : ∀ v, 0 ≤ c v ∧ c v ≤ b) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) :
    ((μ γ n)[|histEvent ω₀ X₀ k]).real
        {ω | ε * condMean γ ω₀ X₀ k c
          < |∑ v ∈ shell ω X₀ (k + 1), c v - condMean γ ω₀ X₀ k c|}
      ≤ 2 * Real.exp (-(ε ^ 2 * condMean γ ω₀ X₀ k c) / (3 * b)) := by
  set E := histEvent ω₀ X₀ k with hE
  set P := (μ γ n)[|E] with hP
  set m := condMean γ ω₀ X₀ k c with hm
  let Y : {v // v ∉ ball ω₀ X₀ k} → Ω n → ℝ := fun v ω => c v * haloInd ω (shell ω₀ X₀ k) v
  have hsum : ∀ ω, ∑ i ∈ (univ : Finset {v // v ∉ ball ω₀ X₀ k}), Y i ω
      = haloSum c (ball ω₀ X₀ k)ᶜ (shell ω₀ X₀ k) ω := by
    intro ω
    unfold haloSum
    exact (Finset.sum_subtype (ball ω₀ X₀ k)ᶜ (fun x => mem_compl)
      (fun v => c v * haloInd ω (shell ω₀ X₀ k) v)).symm
  have hint : ∫ ω, ∑ i ∈ (univ : Finset {v // v ∉ ball ω₀ X₀ k}), Y i ω ∂P = m := by
    simp_rw [hsum]
    exact integral_cond_haloSum γ ω₀ X₀ k c hE0
  have hch := Chernoff.chernoff_strict (μ := P) (Y := Y) (s := univ) (b := b) (ε := ε) hb
    (iIndepFun_cond_shell γ ω₀ X₀ k c hE0) (fun i => (measurable_config _).aemeasurable)
    (fun i _ => Filter.Eventually.of_forall fun ω =>
      ⟨mul_nonneg (hc i).1 (haloInd_nonneg _ _ _),
        (mul_le_of_le_one_right (hc i).1 (haloInd_le_one _ _ _)).trans (hc i).2⟩)
    hε0 hε1
  rw [hint] at hch
  refine le_trans ?_ hch
  have hEm : MeasurableSet E := measurableSet_config E
  have h1 : ∀ T : Set (Ω n), P.real T = P.real (E ∩ T) := by
    intro T
    simp only [Measure.real, hP, cond_inter_self hEm]
  rw [h1]
  refine measureReal_mono ?_
  rintro ω ⟨hωE, hω⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hsum, ← sum_shell_succ_eq hωE]
  exact hω

end Deferred

/-! ## Part 3: the good events and the one-step bound -/

section OneStep

/-- Law of total probability, in the form used to pass from the conditional Chernoff bounds
to `eqn:good-event-bound`: if the conditional probability of `Bad` given every positive
probability fiber of `T` meeting `G` is at most `c`, then `P[G ∩ Bad] ≤ c`. -/
theorem measureReal_inter_le_of_cond {Ω' τ : Type*} [Fintype Ω'] [MeasurableSpace Ω']
    [DiscreteMeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P] (T : Ω' → τ)
    (G Bad : Set Ω') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ω₀ ∈ G, P (T ⁻¹' {T ω₀}) ≠ 0 → (P[|T ⁻¹' {T ω₀}]).real Bad ≤ c) :
    P.real (G ∩ Bad) ≤ c := by
  classical
  let I : Finset τ := (univ.filter (· ∈ G)).image T
  have hsub : G ∩ Bad ⊆ ⋃ t ∈ I, (T ⁻¹' {t} ∩ Bad) := by
    rintro ω ⟨hG, hB⟩
    simp only [Set.mem_iUnion]
    exact ⟨T ω, mem_image.2 ⟨ω, by simp [hG], rfl⟩, rfl, hB⟩
  have hstep : ∀ t ∈ I, P.real (T ⁻¹' {t} ∩ Bad) ≤ c * P.real (T ⁻¹' {t}) := by
    intro t ht
    obtain ⟨ω₀, hω₀, rfl⟩ := mem_image.1 ht
    have hG : ω₀ ∈ G := by simpa using hω₀
    by_cases h0 : P (T ⁻¹' {T ω₀}) = 0
    · have hz : P.real (T ⁻¹' {T ω₀}) = 0 := by simp [Measure.real, h0]
      have : P.real (T ⁻¹' {T ω₀} ∩ Bad) ≤ P.real (T ⁻¹' {T ω₀}) :=
        measureReal_mono Set.inter_subset_left
      rw [hz] at this ⊢
      linarith
    · have hc' := h ω₀ hG h0
      have hpos : 0 < P.real (T ⁻¹' {T ω₀}) :=
        ENNReal.toReal_pos h0 (measure_ne_top _ _)
      have heq : (P[|T ⁻¹' {T ω₀}]).real Bad
          = (P.real (T ⁻¹' {T ω₀}))⁻¹ * P.real (T ⁻¹' {T ω₀} ∩ Bad) := by
        simp only [Measure.real, cond_apply (MeasurableSet.of_discrete) P Bad,
          ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [heq, inv_mul_le_iff₀ hpos] at hc'
      linarith
  have hdisj : Set.PairwiseDisjoint (I : Set τ) fun t => T ⁻¹' {t} := by
    intro s _ t _ hst
    exact Set.disjoint_left.2 fun ω hs ht => hst (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs ht
      rw [← hs, ← ht])
  calc P.real (G ∩ Bad) ≤ P.real (⋃ t ∈ I, (T ⁻¹' {t} ∩ Bad)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ t ∈ I, P.real (T ⁻¹' {t} ∩ Bad) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ I, c * P.real (T ⁻¹' {t}) := sum_le_sum hstep
    _ = c * P.real (⋃ t ∈ I, T ⁻¹' {t}) := by
        rw [← mul_sum, measureReal_biUnion_finset hdisj fun _ _ => MeasurableSet.of_discrete]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hc
    _ = c := mul_one c

/-- The deterministic sequence `w̄_k` of `thm:main-shells-martingale` at size `n`, with
`w̄_0 = λ S^(1-δ/2)`: `wbar` of `MartingaleSteps.lean` with `G = Γ(3-γ)`, `S = Ssum γ n`,
`δ = γ - 2`. With `λ = lamW γ n` it is `AsymShells.wb (lamW γ) (Ssum γ) (Γ(3-γ)) γ n`. -/
noncomputable abbrev wseq (γ : ℝ) (n : ℕ) (lam : ℝ) : ℕ → ℝ :=
  wbar lam (Real.Gamma (3 - γ)) (Ssum γ n) (γ - 2)

/-- The good event `Ω_k` of Part 3 of the proof of `thm:main-shells-martingale`, for the seed
`X₀`, the deterministic sequence `w` and the accuracy `ε̂`: for all `1 ≤ j ≤ k`,
`|W_j - w_j| ≤ ε_j w_j` and `||V(j)| - w_{j-1}| ≤ ε_j w_{j-1}`, with `ε_j = 4 j ε̂`. -/
def Good (γ : ℝ) (X₀ : Finset (Fin n)) (w : ℕ → ℝ) (εh : ℝ) (k : ℕ) : Set (Ω n) :=
  {ω | ∀ j, 1 ≤ j → j ≤ k →
    |Wt γ n (shell ω X₀ j) - w j| ≤ 4 * j * εh * w j ∧
      |((shell ω X₀ j).card : ℝ) - w (j - 1)| ≤ 4 * j * εh * w (j - 1)}

/-- `Ω_0` is the full sample space. -/
theorem Good_zero (γ : ℝ) (X₀ : Finset (Fin n)) (w : ℕ → ℝ) (εh : ℝ) :
    Good γ X₀ w εh 0 = Set.univ := by
  ext ω
  simp only [Good, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro j h1 h2
  omega

theorem Good_anti (γ : ℝ) (X₀ : Finset (Fin n)) (w : ℕ → ℝ) (εh : ℝ) {j k : ℕ} (h : j ≤ k) :
    Good γ X₀ w εh k ⊆ Good γ X₀ w εh j :=
  fun _ hω i hi1 hij => hω i hi1 (hij.trans h)

variable {γ : ℝ}

/-- Part 3 of the proof of `thm:main-shells-martingale`, the deterministic bias of the
conditional means on a good history: on `Ω_k`,
`|E[W_{k+1} | F_k] - w̄_{k+1}| ≤ (ε_k + (2 + ε_k) ε̂) w̄_{k+1}` and
`|E[|V(k+1)| | F_k] - w̄_k| ≤ (ε_k + (2 + ε_k) ε̂) w̄_k`. The hypotheses are the deterministic
requirements at `n`, `k`: `hunif` is `eqn:good-event-bound2` (the conclusion of
`lemma:uniform` for every frontier of weight within a factor `2` of `w̄_k`), `hR` and `hR'`
are the bounds on the corrections `R_k` and `R'_k`. -/
theorem good_history_bias (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) (X₀ : Finset (Fin n))
    {lam : ℝ} (hl : 0 < lam) (hw0 : wseq γ n lam 0 = Wt γ n X₀) {K : ℝ} {k : ℕ}
    (hK : (k : ℝ) + 1 ≤ K) {εh : ℝ} (hε0 : 0 < εh) (hεK : εh ≤ 1 / (8 * K))
    (hunif : ∀ X : Finset (Fin n), wseq γ n lam k / 2 ≤ Wt γ n X →
      Wt γ n X ≤ 2 * wseq γ n lam k →
      |phi γ n X - Wt γ n X| ≤ εh * Wt γ n X ∧ |Hw γ n X - Mval γ n X| ≤ εh * Mval γ n X)
    (hR : 1 ≤ k → 2 * ∑ j ∈ range k, wseq γ n lam j ≤ εh * wseq γ n lam (k + 1))
    (hR' : 1 ≤ k →
      (X₀.card : ℝ) + 2 * ∑ j ∈ Ico 1 k, wseq γ n lam (j - 1) ≤ εh * wseq γ n lam k)
    {ω₀ : Ω n} (hω₀ : ω₀ ∈ Good γ X₀ (wseq γ n lam) εh k) :
    |condMean γ ω₀ X₀ k (wt γ n) - wseq γ n lam (k + 1)|
        ≤ (4 * k * εh + (2 + 4 * k * εh) * εh) * wseq γ n lam (k + 1) ∧
      |condMean γ ω₀ X₀ k (fun _ => 1) - wseq γ n lam k|
        ≤ (4 * k * εh + (2 + 4 * k * εh) * εh) * wseq γ n lam k := by
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hS : 0 < Ssum γ n :=
    lt_of_lt_of_le (by exact_mod_cast hn) (n_le_S (by linarith : (1 : ℝ) < γ))
  have hwpos : ∀ j, 0 < wseq γ n lam j := fun j => wbar_pos hl hG hS j
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKpos : 0 < K := by linarith
  have hεK' : εh * K ≤ 1 / 8 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K)).1 hεK
    linarith
  have hdev : ∀ j ≤ k,
      |Wt γ n (shell ω₀ X₀ j) - wseq γ n lam j| ≤ 4 * j * εh * wseq γ n lam j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [shell_zero, hw0]; simp
    · exact (hω₀ j hj1 hj).1
  have hhalf : ∀ j ≤ k, 4 * (j : ℝ) * εh ≤ 1 / 2 := by
    intro j hj
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj
    nlinarith [mul_nonneg (sub_nonneg.2 (show (j : ℝ) ≤ K - 1 by linarith)) hε0.le]
  have hW2 : ∀ j ≤ k, wseq γ n lam j / 2 ≤ Wt γ n (shell ω₀ X₀ j) ∧
      Wt γ n (shell ω₀ X₀ j) ≤ 2 * wseq γ n lam j := by
    intro j hj
    have h1 := abs_le.1 (hdev j hj)
    have h2' := hhalf j hj
    have h3' := hwpos j
    have h4 := mul_nonneg (sub_nonneg.2 h2') h3'.le
    constructor <;> nlinarith
  have hV2 : ∀ j, 1 ≤ j → j ≤ k →
      ((shell ω₀ X₀ j).card : ℝ) ≤ 2 * wseq γ n lam (j - 1) := by
    intro j hj1 hj
    have h1 := abs_le.1 (hω₀ j hj1 hj).2
    have h2' := hhalf j hj
    have h3' := hwpos (j - 1)
    have h4 := mul_nonneg (sub_nonneg.2 h2') h3'.le
    nlinarith
  obtain ⟨hWlo, hWhi⟩ := hW2 k le_rfl
  obtain ⟨hφ, hH⟩ := hunif (shell ω₀ X₀ k) hWlo hWhi
  have hW0 : 0 ≤ Wt γ n (shell ω₀ X₀ k) := by linarith [hwpos k]
  have hMeq : Mval γ n (shell ω₀ X₀ k)
      = Real.Gamma (3 - γ) * Ssum γ n ^ (1 - (γ - 2)) * Wt γ n (shell ω₀ X₀ k) ^ (γ - 2) := by
    unfold Mval
    have hSp : 0 < Ssum γ n ^ (γ - 2) := Real.rpow_pos_of_pos hS _
    have hS1 : Ssum γ n ^ (1 - (γ - 2)) = Ssum γ n / Ssum γ n ^ (γ - 2) := by
      rw [Real.rpow_sub hS, Real.rpow_one]
    rw [Real.div_rpow hW0 hS.le, hS1]
    field_simp
  have hratio : |Wt γ n (shell ω₀ X₀ k) / wseq γ n lam k - 1| ≤ 4 * k * εh := by
    rw [div_sub_one (hwpos k).ne', abs_div, abs_of_pos (hwpos k), div_le_iff₀ (hwpos k)]
    exact hdev k le_rfl
  have hM := M_sub_wbar_le hl hG hS hW0 (by linarith : (0 : ℝ) < γ - 2)
    (by linarith : γ - 2 ≤ 1) k hratio
  rw [← hMeq] at hM
  have hRm := Rcorr_mem γ ω₀ X₀ k (c := wt γ n) (wt_nonneg γ n)
  have hRle : Rcorr γ ω₀ X₀ k (wt γ n) ≤ εh * wseq γ n lam (k + 1) := by
    refine hRm.2.trans ?_
    have hs : ∑ v ∈ inner ω₀ X₀ k, wt γ n v = ∑ j ∈ range k, Wt γ n (shell ω₀ X₀ j) :=
      Wt_inner ω₀ X₀ γ k
    rw [hs]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have hz : ∑ j ∈ range k, Wt γ n (shell ω₀ X₀ j) = 0 := by rw [hk]; simp
      rw [hz]
      exact mul_nonneg hε0.le (hwpos _).le
    · calc ∑ j ∈ range k, Wt γ n (shell ω₀ X₀ j)
          ≤ ∑ j ∈ range k, 2 * wseq γ n lam j :=
            sum_le_sum fun j hj => (hW2 j (by have := mem_range.1 hj; omega)).2
        _ = 2 * ∑ j ∈ range k, wseq γ n lam j := (mul_sum _ _ _).symm
        _ ≤ _ := hR hk
  have hR'm := Rcorr_mem γ ω₀ X₀ k (c := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hR'le : Rcorr γ ω₀ X₀ k (fun _ => 1) ≤ εh * wseq γ n lam k := by
    refine hR'm.2.trans ?_
    have hs : ∑ _v ∈ inner ω₀ X₀ k, (1 : ℝ) = ∑ j ∈ range k, ((shell ω₀ X₀ j).card : ℝ) := by
      rw [← card_inner]; simp
    rw [hs]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have hz : ∑ j ∈ range k, ((shell ω₀ X₀ j).card : ℝ) = 0 := by rw [hk]; simp
      rw [hz]
      exact mul_nonneg hε0.le (hwpos _).le
    · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hk, shell_zero]
      simp only [zero_add]
      calc (X₀.card : ℝ) + ∑ j ∈ Ico 1 k, ((shell ω₀ X₀ j).card : ℝ)
          ≤ X₀.card + ∑ j ∈ Ico 1 k, 2 * wseq γ n lam (j - 1) :=
            add_le_add_right (sum_le_sum fun j hj =>
              hV2 j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2.le) _
        _ = X₀.card + 2 * ∑ j ∈ Ico 1 k, wseq γ n lam (j - 1) := by rw [mul_sum]
        _ ≤ _ := hR' hk
  constructor
  · rw [condMean_wt]
    exact cond_mean_bias hε0.le hH hM hRm.1 hRle
  · rw [condMean_one]
    exact cond_mean_bias_V hε0.le hφ (hdev k le_rfl) hR'm.1 hR'le

/-- Part 3 of the proof of `thm:main-shells-martingale`, the conditional step: on a history
whose conditional mean `m` of `Z = ∑_{v ∈ V(k+1)} c_v` satisfies
`|m - w| ≤ (ε_k + (2 + ε_k) ε̂) w`, the conditional probability that
`|Z - w| > ε_{k+1} w` is at most `2 exp (-ε̂² w / (6 b))` (conditional Chernoff bound, then
`error_chain_step`). -/
theorem cond_dev_le (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) {c : Fin n → ℝ} {b : ℝ}
    (hb : 0 < b) (hc : ∀ v, 0 ≤ c v ∧ c v ≤ b) {K εh w : ℝ} (hK : (k : ℝ) + 1 ≤ K)
    (hε0 : 0 < εh) (hεK : εh ≤ 1 / (8 * K)) (hw : 0 ≤ w)
    (hbias : |condMean γ ω₀ X₀ k c - w| ≤ (4 * k * εh + (2 + 4 * k * εh) * εh) * w)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) :
    ((μ γ n)[|histEvent ω₀ X₀ k]).real
        {ω | ¬ |∑ v ∈ shell ω X₀ (k + 1), c v - w| ≤ 4 * ((k : ℝ) + 1) * εh * w}
      ≤ 2 * Real.exp (-(εh ^ 2 * w / (6 * b))) := by
  have hm0 : 0 ≤ condMean γ ω₀ X₀ k c := condMean_nonneg γ ω₀ X₀ k fun v => (hc v).1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hε1 : εh ≤ 1 := by
    have : 1 / (8 * K) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hmw : w / 2 ≤ condMean γ ω₀ X₀ k c :=
    (error_chain_step (X := condMean γ ω₀ X₀ k c) hK1 hk0 (by linarith) hε0 hεK hw
      (by simpa using mul_nonneg hε0.le hm0) hbias).2
  have hch := cond_chernoff_shell γ ω₀ X₀ k hb hc hε0.le hε1 hE0
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hch.trans ?_)
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    exact hω (error_chain_step hK1 hk0 (by linarith) hε0 hεK hw (not_lt.1 hcon) hbias).1
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hb.le (sq_nonneg εh))
      (by linarith : 0 ≤ 2 * condMean γ ω₀ X₀ k c - w)]

/-- **The one-step bound `eqn:good-event-bound`**, in conditional form:
`P[Ω_{k+1}ᶜ] ≤ P[Ω_kᶜ] + 4 exp (-ε̂² w̄_{k+1} / (6 w_max))`, for a given `n ≥ 1`, a given
`k < K` and `0 < ε̂ ≤ 1/(8K)`, under the deterministic requirements at `n`, `k` that the paper
checks "for `n` large": `hunif` (`eqn:good-event-bound2`: the conclusion of `lemma:uniform`
with accuracy `ε̂` for every frontier of weight within a factor `2` of `w̄_k`), `hR` and
`hR'` (the corrections `R_k`, `R'_k` of `eqn:conditional-means` are at most `ε̂ w̄_{k+1}` and
`ε̂ w̄_k`), and `hcmp` (comparison of the two Chernoff exponents,
`w̄_k ≥ w̄_{k+1} / w_max`). The seed `X₀` is arbitrary, with `W(X₀) = w̄_0`.

Proof: `Ω_k` is partitioned according to the history (`hist`); on each history of positive
probability the conditional Chernoff bound (`cond_dev_le`, twice) and the bias estimate
(`good_history_bias`) apply, and the law of total probability
(`measureReal_inter_le_of_cond`) sums the pieces. -/
theorem one_step (h2 : 2 < γ) (h3 : γ < 3) (hn : 1 ≤ n) (X₀ : Finset (Fin n))
    {lam : ℝ} (hl : 0 < lam) (hw0 : wseq γ n lam 0 = Wt γ n X₀) {K : ℝ} {k : ℕ}
    (hK : (k : ℝ) + 1 ≤ K) {εh : ℝ} (hε0 : 0 < εh) (hεK : εh ≤ 1 / (8 * K))
    (hunif : ∀ X : Finset (Fin n), wseq γ n lam k / 2 ≤ Wt γ n X →
      Wt γ n X ≤ 2 * wseq γ n lam k →
      |phi γ n X - Wt γ n X| ≤ εh * Wt γ n X ∧ |Hw γ n X - Mval γ n X| ≤ εh * Mval γ n X)
    (hR : 1 ≤ k → 2 * ∑ j ∈ range k, wseq γ n lam j ≤ εh * wseq γ n lam (k + 1))
    (hR' : 1 ≤ k →
      (X₀.card : ℝ) + 2 * ∑ j ∈ Ico 1 k, wseq γ n lam (j - 1) ≤ εh * wseq γ n lam k)
    (hcmp : wseq γ n lam (k + 1) ≤ wseq γ n lam k * wmax γ n) :
    (μ γ n).real (Good γ X₀ (wseq γ n lam) εh (k + 1))ᶜ
      ≤ (μ γ n).real (Good γ X₀ (wseq γ n lam) εh k)ᶜ
        + 4 * Real.exp (-(εh ^ 2 * wseq γ n lam (k + 1) / (6 * wmax γ n))) := by
  have hG : 0 < Real.Gamma (3 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hS : 0 < Ssum γ n :=
    lt_of_lt_of_le (by exact_mod_cast hn) (n_le_S (by linarith : (1 : ℝ) < γ))
  have hwpos : ∀ j, 0 < wseq γ n lam j := fun j => wbar_pos hl hG hS j
  have hwm : 0 < wmax γ n := lt_of_lt_of_le one_pos (one_le_wmax (by linarith) hn)
  set e := Real.exp (-(εh ^ 2 * wseq γ n lam (k + 1) / (6 * wmax γ n))) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set G := Good γ X₀ (wseq γ n lam) εh k with hGdef
  let BadW : Set (Ω n) := {ω | ¬ |∑ v ∈ shell ω X₀ (k + 1), wt γ n v - wseq γ n lam (k + 1)|
    ≤ 4 * ((k : ℝ) + 1) * εh * wseq γ n lam (k + 1)}
  let BadV : Set (Ω n) := {ω | ¬ |∑ _v ∈ shell ω X₀ (k + 1), (1 : ℝ) - wseq γ n lam k|
    ≤ 4 * ((k : ℝ) + 1) * εh * wseq γ n lam k}
  have hsub : (Good γ X₀ (wseq γ n lam) εh (k + 1))ᶜ ⊆ Gᶜ ∪ ((G ∩ BadW) ∪ (G ∩ BadV)) := by
    intro ω hω
    by_cases hg : ω ∈ G
    · right
      by_contra hcon
      apply hω
      intro j hj1 hj
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · exact hg j hj1 (by omega)
      · have hjk : j = k + 1 := by omega
        subst hjk
        have hW : ¬ ω ∈ BadW := fun h => hcon (Or.inl ⟨hg, h⟩)
        have hV : ¬ ω ∈ BadV := fun h => hcon (Or.inr ⟨hg, h⟩)
        simp only [BadW, BadV, Set.mem_ofPred_eq, not_not, sum_const, nsmul_eq_mul,
          mul_one] at hW hV
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast, Nat.add_sub_cancel]
        exact ⟨hW, hV⟩
    · exact Or.inl hg
  have hbias : ∀ ω₀ ∈ G, _ := fun ω₀ hω₀ =>
    good_history_bias h2 h3 hn X₀ hl hw0 hK hε0 hεK hunif hR hR' hω₀
  have hBW : (μ γ n).real (G ∩ BadW) ≤ 2 * e := by
    refine measureReal_inter_le_of_cond (μ γ n) (fun ω => hist ω X₀ k) _ _ (by positivity) ?_
    intro ω₀ hω₀ h0
    simp only [hist_preimage] at h0 ⊢
    exact cond_dev_le γ ω₀ X₀ k hwm
      (fun v => ⟨wt_nonneg γ n v, wt_le_wmax (by linarith) v⟩) hK hε0 hεK (hwpos _).le
      (hbias ω₀ hω₀).1 h0
  have hBV : (μ γ n).real (G ∩ BadV) ≤ 2 * e := by
    refine measureReal_inter_le_of_cond (μ γ n) (fun ω => hist ω X₀ k) _ _ (by positivity) ?_
    intro ω₀ hω₀ h0
    simp only [hist_preimage] at h0 ⊢
    refine (cond_dev_le γ ω₀ X₀ k one_pos (c := fun _ => 1) (fun v => ⟨zero_le_one, le_rfl⟩)
      hK hε0 hεK (hwpos _).le (hbias ω₀ hω₀).2 h0).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg εh) (sub_nonneg.2 hcmp)]
  calc (μ γ n).real (Good γ X₀ (wseq γ n lam) εh (k + 1))ᶜ
      ≤ (μ γ n).real (Gᶜ ∪ ((G ∩ BadW) ∪ (G ∩ BadV))) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (μ γ n).real Gᶜ + ((μ γ n).real (G ∩ BadW) + (μ γ n).real (G ∩ BadV)) :=
        (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ (μ γ n).real Gᶜ + 4 * e := by linarith

end OneStep

end Exploration

end ChungLuShells
