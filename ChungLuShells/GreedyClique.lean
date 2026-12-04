/-
  The central (greedy) clique `C_n` of the Chung-Lu model on the concrete probability space
  of `CLModel.lean`: the probabilistic part of Theorems `thm:clique-size` and
  `thm:clique-weight` (Section `sec:cliques`), and the facts on `D_n = C_n \ C̄_n` used in
  Section `sec:halocentralclique` (`eq:Dn-size`, `eq:Dn-weight`, `eq:greedy-independence`).

  * Part 1: the greedy clique `greedy ω` (vertices scanned in order of increasing index, a
    vertex is added when it is adjacent to all the vertices previously added), with its
    characterization `mem_greedy_iff`, the clique property, the prefix property, the
    congruence principle `mem_greedy_congr` ("the construction only examines edges towards
    accepted vertices") and the dependence on the edges among the vertices `≤ i`.
  * Part 2: the certified clique is contained almost surely, `ae_Cbar_subset_greedy`
    (`eq:C>imax`).
  * Part 3: `P[i ∈ C_n] ≤ q_i` for `i > i_max` (`eq:clique-prob-ub`) and the sandwich
    `i_max ≤ E|C_n| ≤ i_max + Σ q_i` (`eq:exp-clique-ub`).
  * Part 4: `W(C̄_n) ≤ E[W(C_n)] ≤ W(C̄_n) + √S (E|C_n| - i_max)`.
  * Part 5: the hypothesis-free Theorems `thm:clique-size` and `thm:clique-weight`
    (`2 < γ < 3`), with the laws of large numbers stated for the family of spaces `Ω n`
    (`ProbFamily.TendstoInProb`).
  * Part 6: `D_n`, the identities `eq:Dn-size` and `eq:Dn-weight`, and the independence
    property `eq:greedy-independence`.
-/
import Mathlib
import ChungLuShells.CLModel
import ChungLuShells.AsymWeights
import ChungLuShells.ProbFamily

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Real
open scoped ENNReal

namespace ChungLuShells

namespace GreedyClique

open CLModel HaloAssembly CliqueSteps CliqueAssembly AsymWeights ProbFamily

variable {n : ℕ}

/-! ### Part 1: the greedy clique -/

/-- The greedy clique restricted to the vertices of index `< k`: vertices are examined in
order of increasing index, and vertex `k` is added if it is adjacent to every vertex
previously added. -/
def greedyUpTo (ω : Ω n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 =>
    if h : k < n then
      if ∀ j ∈ greedyUpTo ω k, adj ω ⟨k, h⟩ j then insert ⟨k, h⟩ (greedyUpTo ω k)
      else greedyUpTo ω k
    else greedyUpTo ω k

/-- The central clique `C_n` of Section `sec:cliques` (the "greedy clique"): built greedily,
examining vertices in order of increasing index (decreasing weight); starting from the empty
set, a vertex is added if it is adjacent to every vertex previously added. -/
def greedy (ω : Ω n) : Finset (Fin n) := greedyUpTo ω n

theorem greedyUpTo_zero (ω : Ω n) : greedyUpTo ω 0 = ∅ := rfl

theorem greedyUpTo_succ (ω : Ω n) (k : ℕ) :
    greedyUpTo ω (k + 1) =
      if h : k < n then
        if ∀ j ∈ greedyUpTo ω k, adj ω ⟨k, h⟩ j then insert ⟨k, h⟩ (greedyUpTo ω k)
        else greedyUpTo ω k
      else greedyUpTo ω k := rfl

/-- The vertices of `greedyUpTo ω k` have index `< k`. -/
theorem lt_of_mem_greedyUpTo {ω : Ω n} {k : ℕ} {i : Fin n} (h : i ∈ greedyUpTo ω k) :
    (i : ℕ) < k := by
  induction k with
  | zero => simp [greedyUpTo_zero] at h
  | succ k ih =>
    rw [greedyUpTo_succ] at h
    split_ifs at h with h1 h2
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact Nat.lt_succ_self k
      · exact (ih h).trans (Nat.lt_succ_self k)
    · exact (ih h).trans (Nat.lt_succ_self k)
    · exact (ih h).trans (Nat.lt_succ_self k)

/-- The decision on vertex `i`: it is accepted iff it is adjacent to all the vertices
accepted before it. -/
theorem mem_greedyUpTo_succ_self {ω : Ω n} (i : Fin n) :
    i ∈ greedyUpTo ω (i + 1) ↔ ∀ j ∈ greedyUpTo ω i, adj ω i j := by
  rw [greedyUpTo_succ, dite_eq_left i.isLt]
  have hi : i ∉ greedyUpTo ω i := fun h => lt_irrefl _ (lt_of_mem_greedyUpTo h)
  split_ifs with h
  · simpa using h
  · simpa [hi] using h

/-- Later steps do not change the decision on earlier vertices. -/
theorem mem_greedyUpTo_succ_of_ne {ω : Ω n} {k : ℕ} {j : Fin n} (h : (j : ℕ) ≠ k) :
    j ∈ greedyUpTo ω (k + 1) ↔ j ∈ greedyUpTo ω k := by
  rw [greedyUpTo_succ]
  split_ifs with h1 h2
  · have : j ≠ ⟨k, h1⟩ := fun e => h (by rw [e])
    simp [this]
  · rfl
  · rfl

theorem mem_greedyUpTo_iff_self {ω : Ω n} {k : ℕ} {j : Fin n} :
    j ∈ greedyUpTo ω k ↔ (j : ℕ) < k ∧ j ∈ greedyUpTo ω (j + 1) := by
  induction k with
  | zero => simp [greedyUpTo_zero]
  | succ k ih =>
    by_cases h : (j : ℕ) = k
    · subst h; simp
    · rw [mem_greedyUpTo_succ_of_ne h, ih]
      have : (j : ℕ) < k ↔ (j : ℕ) < k + 1 := by omega
      rw [this]

theorem mem_greedy_iff_self {ω : Ω n} {j : Fin n} :
    j ∈ greedy ω ↔ j ∈ greedyUpTo ω (j + 1) := by
  rw [greedy, mem_greedyUpTo_iff_self]
  simp

/-- **Prefix property**: the greedy clique restricted to the vertices of index `< k` is the
set built by the first `k` steps of the construction. -/
theorem mem_greedyUpTo_iff {ω : Ω n} {k : ℕ} {j : Fin n} :
    j ∈ greedyUpTo ω k ↔ (j : ℕ) < k ∧ j ∈ greedy ω := by
  rw [mem_greedyUpTo_iff_self, mem_greedy_iff_self]

/-- Prefix property, as an identity of finite sets. -/
theorem greedyUpTo_eq_filter (ω : Ω n) (k : ℕ) :
    greedyUpTo ω k = (greedy ω).filter fun j : Fin n => (j : ℕ) < k := by
  ext j
  rw [mem_greedyUpTo_iff, Finset.mem_filter, and_comm]

/-- **Characterization of the greedy clique**: vertex `i` belongs to `C_n` iff it is
adjacent to every vertex of `C_n` of smaller index. -/
theorem mem_greedy_iff {ω : Ω n} {i : Fin n} :
    i ∈ greedy ω ↔ ∀ j ∈ greedy ω, j < i → adj ω i j := by
  rw [mem_greedy_iff_self, mem_greedyUpTo_succ_self]
  constructor
  · intro h j hj hji
    exact h j (mem_greedyUpTo_iff.2 ⟨hji, hj⟩)
  · intro h j hj
    obtain ⟨h1, h2⟩ := mem_greedyUpTo_iff.1 hj
    exact h j h2 h1

/-- The greedy clique is a clique. -/
theorem adj_of_mem_greedy {ω : Ω n} {i j : Fin n} (hi : i ∈ greedy ω) (hj : j ∈ greedy ω)
    (hne : i ≠ j) : adj ω i j := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact adj_symm (mem_greedy_iff.1 hj i hi h)
  · exact mem_greedy_iff.1 hi j hj h

/-- The greedy clique is a clique of the graph `graph ω`. -/
theorem isClique_greedy (ω : Ω n) : (graph ω).IsClique (greedy ω : Set (Fin n)) := by
  intro i hi j hj hne
  exact graph_adj.2 ⟨hne, adj_of_mem_greedy hi hj hne⟩

/-- A vertex adjacent to all the vertices of smaller index is in the greedy clique. -/
theorem mem_greedy_of_adj {ω : Ω n} {i : Fin n} (h : ∀ j : Fin n, j < i → adj ω i j) :
    i ∈ greedy ω :=
  mem_greedy_iff.2 fun j _ hji => h j hji

/-- A prefix of pairwise adjacent vertices is contained in the greedy clique. -/
theorem prefix_subset_greedy {ω : Ω n} {m : ℕ}
    (h : ∀ i j : Fin n, j < i → (i : ℕ) < m → adj ω i j) {i : Fin n} (hi : (i : ℕ) < m) :
    i ∈ greedy ω :=
  mem_greedy_of_adj fun j hji => h i j hji hi

/-- **Congruence principle for the greedy construction** ("it only examines edges towards
accepted vertices"): if two configurations agree on all the edges `{k, l}` with
`l < k ≤ m` and `l` accepted in the first one, then they accept the same vertices among those
of index `≤ m`. -/
theorem mem_greedy_congr {ω ω' : Ω n} (m : Fin n)
    (h : ∀ k l : Fin n, l < k → k ≤ m → l ∈ greedy ω → ω s(k, l) = ω' s(k, l)) :
    ∀ k : Fin n, k ≤ m → (k ∈ greedy ω ↔ k ∈ greedy ω') := by
  suffices H : ∀ N : ℕ, ∀ k : Fin n, (k : ℕ) < N → k ≤ m → (k ∈ greedy ω ↔ k ∈ greedy ω') from
    fun k hk => H (k + 1) k (Nat.lt_succ_self _) hk
  intro N
  induction N with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ N ih =>
    intro k hkN hkm
    have hprev : ∀ l : Fin n, l < k → (l ∈ greedy ω ↔ l ∈ greedy ω') := fun l hl =>
      ih l (lt_of_lt_of_le (Fin.lt_def.1 hl) (Nat.lt_succ_iff.1 hkN)) (hl.le.trans hkm)
    rw [mem_greedy_iff, mem_greedy_iff]
    constructor
    · intro hk l hl hlk
      have hl' := (hprev l hlk).2 hl
      have := hk l hl' hlk
      rw [adj_iff] at this ⊢
      rw [← h k l hlk hkm hl']; exact this
    · intro hk l hl hlk
      have := hk l ((hprev l hlk).1 hl) hlk
      rw [adj_iff] at this ⊢
      rw [h k l hlk hkm hl]; exact this

/-- The edges among the vertices of index `≤ i`. -/
def lowEdges (i : Fin n) : Set (Edge n) := {e | ∃ k l : Fin n, l < k ∧ k ≤ i ∧ e = s(k, l)}

theorem lowEdges_mono {i j : Fin n} (h : i ≤ j) : lowEdges i ⊆ lowEdges j := by
  rintro e ⟨k, l, hlk, hki, rfl⟩
  exact ⟨k, l, hlk, hki.trans h, rfl⟩

/-- An edge `{i, j}` with `j < i` is not among the edges between vertices of index `≤ j`. -/
theorem not_mem_lowEdges {i j : Fin n} (hji : j < i) : s(i, j) ∉ lowEdges j := by
  rintro ⟨k, l, hlk, hkj, heq⟩
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (hji.trans_le hkj) (lt_irrefl _)
  · exact absurd (hlk.trans hji) (lt_irrefl _)

/-- "The event `i ∈ C_n` is determined by the edges among the vertices `1, …, i`"
(Section `sec:halocentralclique`). -/
theorem dependsOn_mem_greedy (i : Fin n) :
    DependsOn (fun ω : Ω n => i ∈ greedy ω) (lowEdges i) := by
  intro ω ω' h
  exact propext (mem_greedy_congr i (fun k l hlk hki _ => h _ ⟨k, l, hlk, hki, rfl⟩) i le_rfl)

/-- Section `sec:halocentralclique`, case `i < j` of `eq:greedy-independence`: the joint
event `{j ∈ C_n, i ∉ C_n}` does not depend on the edge `{i, j}`, because on the event
`i ∉ C_n` (which is determined by the edges among the vertices `1, …, i`) the greedy
construction never examines the edge `{i, j}`. -/
theorem dependsOn_mem_greedy_and_not {i j : Fin n} (hij : i < j) :
    DependsOn (fun ω : Ω n => j ∈ greedy ω ∧ i ∉ greedy ω) ({s(i, j)}ᶜ : Set (Edge n)) := by
  intro ω ω' h
  have hne : ∀ k l : Fin n, s(k, l) ≠ s(i, j) → ω s(k, l) = ω' s(k, l) := fun k l hkl => h _ hkl
  have hi : i ∈ greedy ω ↔ i ∈ greedy ω' := by
    refine mem_greedy_congr i (fun k l hlk hki _ => hne k l ?_) i le_rfl
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2; exact absurd (hlk.trans hij) (lt_irrefl _)
    · subst h1 h2; exact absurd (hij.trans_le hki) (lt_irrefl _)
  by_cases hiω : i ∈ greedy ω
  · have hiω' := hi.1 hiω
    simp [hiω, hiω']
  · have hiω' : i ∉ greedy ω' := fun h' => hiω (hi.2 h')
    have hj : j ∈ greedy ω ↔ j ∈ greedy ω' := by
      refine mem_greedy_congr j (fun k l hlk _ hl => hne k l ?_) j le_rfl
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2; exact absurd (hlk.trans hij) (lt_irrefl _)
      · subst h1 h2; exact hiω hl
    simp [hiω, hiω', hj]

/-- Expectation of a sum over the greedy clique, as a sum of membership probabilities. -/
theorem integral_sum_greedy (q : Edge n → ℝ) (f : Fin n → ℝ) :
    ∫ ω, ∑ i ∈ greedy ω, f i ∂(bernProd q) =
      ∑ i, f i * (bernProd q).real {ω | i ∈ greedy ω} := by
  have h : ∀ ω : Ω n, ∑ i ∈ greedy ω, f i =
      ∑ i, Set.indicator {ω : Ω n | i ∈ greedy ω} (fun _ => f i) ω := by
    intro ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => integrable_config _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (measurableSet_config _), smul_eq_mul, mul_comm]

/-- `E|C_n| = Σ_i P[i ∈ C_n]` (`eq:exp-clique`). -/
theorem integral_card_greedy (q : Edge n → ℝ) :
    ∫ ω, ((greedy ω).card : ℝ) ∂(bernProd q) = ∑ i, (bernProd q).real {ω | i ∈ greedy ω} := by
  have := integral_sum_greedy q (fun _ => (1 : ℝ))
  simpa using this

/-! ### Part 2: the certified clique is contained almost surely -/

section certified

variable {γ : ℝ}

theorem mem_Cbar {i : Fin n} : i ∈ Cbar γ n ↔ (i : ℕ) < imax γ n := by
  simp [Cbar]

/-- `|C̄_n| = i_max`. -/
theorem card_Cbar (h2 : 2 < γ) (n : ℕ) : (Cbar γ n).card = imax γ n := by
  have hle := imax_le_n h2 n
  rw [Cbar, Finset.card_filter]
  refine (Fin.sum_univ_eq_sum_range (fun i => if i < imax γ n then 1 else 0) n).trans ?_
  rw [← Finset.card_filter]
  have : (Finset.range n).filter (fun i => i < imax γ n) = Finset.range (imax γ n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

/-- `eq:pij`: `p_{ij} = min((x_n²/(ij))^(1/(γ-1)), 1)`, for the vertices `i, j : Fin n` (of
paper index `i+1`, `j+1`). -/
theorem pr_eq_pij (h2 : 2 < γ) (i j : Fin n) :
    pr γ n i j = pij (xn γ n) (1 / (γ - 1)) ((i : ℕ) + 1 : ℝ) ((j : ℕ) + 1 : ℝ) := by
  have hn : 1 ≤ n := i.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 < Ssum γ n := S_pos (by linarith) hn
  have hi : (0 : ℝ) < (i : ℕ) + 1 := by positivity
  have hj : (0 : ℝ) < (j : ℕ) + 1 := by positivity
  unfold pr pij wt xn
  rw [pij_rewrite hn' hS hi hj (by linarith), neg_div]

/-- "`w_i w_j ≥ S` implies `p_{ij} = 1`": two vertices of the certified clique are adjacent
with probability one. -/
theorem pr_eq_one_of_mem_Cbar (h2 : 2 < γ) {i j : Fin n} (hi : i ∈ Cbar γ n)
    (hj : j ∈ Cbar γ n) : pr γ n i j = 1 := by
  rw [pr_eq_pij h2, pij]
  refine min_eq_right ?_
  have hx := (imax_le_xn h2 n).1
  have hi' : ((i : ℕ) : ℝ) + 1 ≤ imax γ n := by exact_mod_cast mem_Cbar.1 hi
  have hj' : ((j : ℕ) : ℝ) + 1 ≤ imax γ n := by exact_mod_cast mem_Cbar.1 hj
  have hi0 : (0 : ℝ) < (i : ℕ) + 1 := by positivity
  have hj0 : (0 : ℝ) < (j : ℕ) + 1 := by positivity
  refine Real.one_le_rpow ?_ (by have : 0 < γ - 1 := by linarith
                                 positivity)
  rw [one_le_div (by positivity)]
  nlinarith [mul_le_mul (hi'.trans hx) (hj'.trans hx) hj0.le (hi0.le.trans (hi'.trans hx))]

/-- "`w_i ≤ √S` for `i > i_max`": the vertices outside the certified clique have weight at
most `√S`. -/
theorem wt_le_sqrt_of_not_mem_Cbar (h2 : 2 < γ) {i : Fin n} (hi : i ∉ Cbar γ n) :
    wt γ n i ≤ √(Ssum γ n) := by
  have hn : 1 ≤ n := i.pos
  have hS : 0 < Ssum γ n := S_pos (by linarith) hn
  have hw : 0 < wt γ n i := wt_pos (by linarith) i
  have hx := (imax_le_xn h2 n).2
  have hx0 := xn_nonneg h2 n
  have hi' : (imax γ n : ℝ) ≤ (i : ℕ) := by
    have := mem_Cbar.not.1 hi
    exact_mod_cast not_lt.1 this
  have hi0 : (0 : ℝ) < (i : ℕ) + 1 := by positivity
  have hp : pr γ n i i ≤ 1 := (pr_mem_Icc γ n i i).2
  have hle : wt γ n i * wt γ n i / Ssum γ n ≤ 1 := by
    have h1 := pr_eq_pij h2 i i
    have h2' : pij (xn γ n) (1 / (γ - 1)) ((i : ℕ) + 1 : ℝ) ((i : ℕ) + 1 : ℝ) =
        (xn γ n ^ 2 / (((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ))) ^ (1 / (γ - 1)) := by
      rw [pij]
      refine min_eq_left (Real.rpow_le_one (by positivity) ?_ ?_)
      · rw [div_le_one (by positivity)]
        nlinarith
      · have : 0 < γ - 1 := by linarith
        positivity
    have h3 : wt γ n i * wt γ n i / Ssum γ n =
        (xn γ n ^ 2 / (((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ))) ^ (1 / (γ - 1)) := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      unfold wt xn
      rw [pij_rewrite hn' hS hi0 hi0 (by linarith), neg_div]
    rw [h3, ← h2']
    exact (pij_mem_unit _ _ hi0.le hi0.le).2
  rw [div_le_one hS] at hle
  rw [Real.le_sqrt' hw, sq]
  exact hle

/-- **The certified clique is contained in the central clique almost surely**
(`C̄_n ⊆ C_n`, Section `sec:cliques`): the vertices of weight at least `√S` are pairwise
adjacent with probability one, so they all enter `C_n`. -/
theorem ae_Cbar_subset_greedy (h2 : 2 < γ) (n : ℕ) :
    ∀ᵐ ω ∂(μ γ n), Cbar γ n ⊆ greedy ω := by
  have hall : ∀ᵐ ω ∂(μ γ n), ∀ i ∈ Cbar γ n, ∀ j ∈ Cbar γ n, adj ω i j :=
    (eventually_all_finset _).2 fun i hi => (eventually_all_finset _).2 fun j hj =>
      ae_adj_CL (pr_eq_one_of_mem_Cbar h2 hi hj)
  filter_upwards [hall] with ω hω i hi
  refine mem_greedy_of_adj fun j hji => hω i hi j ?_
  exact mem_Cbar.2 ((Fin.lt_def.1 hji).trans (mem_Cbar.1 hi))

/-- `eq:C>imax`: `|C_n| ≥ i_max` almost surely. -/
theorem ae_imax_le_card_greedy (h2 : 2 < γ) (n : ℕ) :
    ∀ᵐ ω ∂(μ γ n), (imax γ n : ℝ) ≤ ((greedy ω).card : ℝ) := by
  filter_upwards [ae_Cbar_subset_greedy h2 n] with ω hω
  rw [← card_Cbar h2 n]
  exact_mod_cast Finset.card_le_card hω

/-- `W(C_n) ≥ W(C̄_n)` almost surely. -/
theorem ae_Wbar_le_Wt_greedy (h2 : 2 < γ) (n : ℕ) :
    ∀ᵐ ω ∂(μ γ n), Wbar γ n ≤ Wt γ n (greedy ω) := by
  filter_upwards [ae_Cbar_subset_greedy h2 n] with ω hω
  rw [← Wt_Cbar h2 n]
  exact Finset.sum_le_sum_of_subset_of_nonneg hω fun i _ _ => wt_nonneg γ n i

/-! ### Part 3: the size sandwich -/

/-- `eq:clique-prob-ub`: for a vertex `i` outside the certified clique,
`P[i ∈ C_n] ≤ Π_{j ∈ C̄_n} p_{ij}` ("`i ∈ C_n` only if `i` is connected to all vertices
`1, …, i_max`", and the edges are independent). -/
theorem prob_mem_greedy_le (h2 : 2 < γ) {i : Fin n} (hi : i ∉ Cbar γ n) :
    (μ γ n).real {ω | i ∈ greedy ω} ≤ ∏ j ∈ Cbar γ n, pr γ n i j := by
  classical
  have hsub : ∀ᵐ ω ∂(μ γ n), ω ∈ {ω : Ω n | i ∈ greedy ω} →
      ω ∈ {ω : Ω n | ∀ e ∈ (Cbar γ n).image (fun j => s(i, j)), ω e = true} := by
    filter_upwards [ae_Cbar_subset_greedy h2 n] with ω hω hi' e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    exact adj_of_mem_greedy hi' (hω hj) (by rintro rfl; exact hi hj)
  refine (measureReal_mono_of_ae hsub).trans (le_of_eq ?_)
  refine (bernProd_real_all_true (pe_mem_Icc γ n) _).trans ?_
  rw [Finset.prod_image fun a _ b _ h => Sym2.congr_right.1 h]
  rfl

/-- The product of `eq:clique-prob-ub` is the quantity `q_i` of the proof of Theorem
`thm:clique-size` (the vertex `i : Fin n` has paper index `i+1`). -/
theorem prod_Cbar_pr_eq_qi (h2 : 2 < γ) (i : Fin n) :
    ∏ j ∈ Cbar γ n, pr γ n i j = qi (xn γ n) (1 / (γ - 1)) (imax γ n) ((i : ℕ) + 1) := by
  have hle := imax_le_n h2 n
  rw [Cbar, Finset.prod_filter]
  simp only [pr_eq_pij h2]
  refine (Fin.prod_univ_eq_prod_range (fun j => if j < imax γ n then
    pij (xn γ n) (1 / (γ - 1)) ((i : ℕ) + 1 : ℝ) ((j : ℝ) + 1) else 1) n).trans ?_
  rw [← Finset.prod_filter, qi]
  have h1 : (Finset.range n).filter (fun j => j < imax γ n) = Finset.range (imax γ n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2' : Finset.Icc 1 (imax γ n) = (Finset.range (imax γ n)).image (· + 1) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hj1, hj2⟩; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [h1, h2', Finset.prod_image fun a _ b _ h => by simpa using h]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  rfl

/-- `eq:clique-prob-ub` with `eq:pij`: `P[i ∈ C_n] ≤ q_i` for `i > i_max`. -/
theorem prob_mem_greedy_le_qi (h2 : 2 < γ) {i : Fin n} (hi : i ∉ Cbar γ n) :
    (μ γ n).real {ω | i ∈ greedy ω} ≤ qi (xn γ n) (1 / (γ - 1)) (imax γ n) ((i : ℕ) + 1) :=
  (prob_mem_greedy_le h2 hi).trans_eq (prod_Cbar_pr_eq_qi h2 i)

/-- `E|C_n|`, the expected size of the central clique. -/
noncomputable def ECn (γ : ℝ) (n : ℕ) : ℝ := ∫ ω, ((greedy ω).card : ℝ) ∂(μ γ n)

/-- `E[W(C_n)]`, the expected weight of the central clique. -/
noncomputable def EWn (γ : ℝ) (n : ℕ) : ℝ := ∫ ω, Wt γ n (greedy ω) ∂(μ γ n)

/-- `eq:C>imax` in expectation: `i_max ≤ E|C_n|`. -/
theorem imax_le_ECn (h2 : 2 < γ) (n : ℕ) : (imax γ n : ℝ) ≤ ECn γ n := by
  have := integral_mono_ae (integrable_const _) (integrable_config (pe γ n) _)
    (ae_imax_le_card_greedy h2 n)
  simpa [ECn] using this

/-- `eq:exp-clique-ub`: `E|C_n| ≤ i_max + Σ_{i=i_max+1}^n q_i`. -/
theorem ECn_le (h2 : 2 < γ) (n : ℕ) : ECn γ n ≤ imax γ n + qsum γ n := by
  have hle := imax_le_n h2 n
  rw [ECn, integral_card_greedy,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < imax γ n)]
  refine add_le_add ?_ ?_
  · have hc : (Finset.univ.filter fun i : Fin n => (i : ℕ) < imax γ n).card = imax γ n :=
      card_Cbar h2 n
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < imax γ n),
          (μ γ n).real {ω | i ∈ greedy ω}
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < imax γ n), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => measureReal_le_one
      _ = imax γ n := by rw [Finset.sum_const, hc]; simp
  · calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < imax γ n),
          (μ γ n).real {ω | i ∈ greedy ω}
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < imax γ n),
            qi (xn γ n) (1 / (γ - 1)) (imax γ n) ((i : ℕ) + 1) := by
          refine Finset.sum_le_sum fun i hi => prob_mem_greedy_le_qi h2 ?_
          rw [mem_Cbar]; exact (Finset.mem_filter.1 hi).2
      _ = qsum γ n := by
          rw [Finset.sum_filter]
          refine (Fin.sum_univ_eq_sum_range (fun i => if ¬ i < imax γ n then
            qi (xn γ n) (1 / (γ - 1)) (imax γ n) (i + 1) else 0) n).trans ?_
          rw [← Finset.sum_filter, qsum]
          have h2' : Finset.Icc (imax γ n + 1) n =
              ((Finset.range n).filter fun i => ¬ i < imax γ n).image (· + 1) := by
            ext j
            simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, Finset.mem_filter]
            constructor
            · rintro ⟨hj1, hj2⟩; exact ⟨j - 1, by omega, by omega⟩
            · rintro ⟨a, ha, rfl⟩; omega
          rw [h2', Finset.sum_image fun a _ b _ h => by simpa using h]

/-- **The size sandwich** (`eq:exp-clique-ub`, and the display before `eq:clique-sandwich`):
`i_max ≤ E|C_n| ≤ i_max + Σ_{i=i_max+1}^n q_i`, for every `n`. This is the hypothesis `hE`
of `AsymWeights.clique_size`. -/
theorem clique_size_sandwich (h2 : 2 < γ) (n : ℕ) :
    (imax γ n : ℝ) ≤ ECn γ n ∧ ECn γ n ≤ imax γ n + qsum γ n :=
  ⟨imax_le_ECn h2 n, ECn_le h2 n⟩

/-! ### Part 4: the weight sandwich -/

/-- Proof of Theorem `thm:clique-weight`: "since `w_i ≤ √S` for `i > i_max`,
`0 ≤ W(C_n) - W(C̄_n) ≤ √S (|C_n| - i_max)`", on the event `C̄_n ⊆ C_n`. -/
theorem Wt_greedy_le (h2 : 2 < γ) {ω : Ω n} (hω : Cbar γ n ⊆ greedy ω) :
    Wt γ n (greedy ω) ≤ Wbar γ n + √(Ssum γ n) * (((greedy ω).card : ℝ) - imax γ n) := by
  have hsum := Finset.sum_sdiff (f := wt γ n) hω
  have hcard := Finset.card_sdiff_add_card_eq_card hω
  rw [card_Cbar h2 n] at hcard
  have hc : ((greedy ω).card : ℝ) - imax γ n = ((greedy ω \ Cbar γ n).card : ℝ) := by
    rw [← hcard]; push_cast; ring
  have hD : ∑ x ∈ greedy ω \ Cbar γ n, wt γ n x ≤
      (greedy ω \ Cbar γ n).card • √(Ssum γ n) :=
    Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      wt_le_sqrt_of_not_mem_Cbar h2 (Finset.mem_sdiff.1 hi).2
  rw [nsmul_eq_mul] at hD
  rw [hc, ← Wt_Cbar h2 n]
  unfold Wt
  linarith

/-- `W(C̄_n) ≤ E[W(C_n)]`. -/
theorem Wbar_le_EWn (h2 : 2 < γ) (n : ℕ) : Wbar γ n ≤ EWn γ n := by
  have := integral_mono_ae (integrable_const _) (integrable_config (pe γ n) _)
    (ae_Wbar_le_Wt_greedy h2 n)
  simpa [EWn] using this

/-- `E[W(C_n)] ≤ W(C̄_n) + √S (E|C_n| - i_max)`. -/
theorem EWn_le (h2 : 2 < γ) (n : ℕ) :
    EWn γ n ≤ Wbar γ n + √(Ssum γ n) * (ECn γ n - imax γ n) := by
  have hmono := integral_mono_ae (integrable_config (pe γ n) _)
    (integrable_config (pe γ n)
      fun ω => Wbar γ n + √(Ssum γ n) * (((greedy ω).card : ℝ) - imax γ n))
    ((ae_Cbar_subset_greedy h2 n).mono fun ω hω => Wt_greedy_le h2 hω)
  refine hmono.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (integrable_config _ _), integral_const_mul,
    integral_sub (integrable_config _ _) (integrable_const _)]
  simp [ECn]

/-- **The weight sandwich** (proof of Theorem `thm:clique-weight`):
`W(C̄_n) ≤ E[W(C_n)] ≤ W(C̄_n) + √S (E|C_n| - i_max)`, for every `n`. This is the hypothesis
`hF` of `AsymWeights.clique_weight`. -/
theorem clique_weight_sandwich (h2 : 2 < γ) (n : ℕ) :
    Wbar γ n ≤ EWn γ n ∧ EWn γ n ≤ Wbar γ n + √(Ssum γ n) * (ECn γ n - imax γ n) :=
  ⟨Wbar_le_EWn h2 n, EWn_le h2 n⟩

/-! ### Part 5: Theorems `thm:clique-size` and `thm:clique-weight` -/

/-- **Theorem `thm:clique-size`** (expectation): `E|C_n| - i_max = O(√i_max)`
(`eq:clique-sandwich`, with `i_max ≤ E|C_n|` for every `n`), and
`E|C_n| ∼ i_max ∼ x_n = n S^(-(γ-1)/2) ∼ ((γ-2)/(γ-1))^((γ-1)/2) n^((3-γ)/2)`. -/
theorem thm_clique_size (h2 : 2 < γ) (h3 : γ < 3) :
    (∀ n, (imax γ n : ℝ) ≤ ECn γ n) ∧
      (fun n => ECn γ n - imax γ n) =O[atTop] (fun n => √(imax γ n : ℝ)) ∧
      (fun n => ECn γ n) ~[atTop] (fun n => (imax γ n : ℝ)) ∧
      (fun n => ECn γ n) ~[atTop] (fun n => xn γ n) ∧
      (fun n => ECn γ n) ~[atTop] (fun n : ℕ => ccl γ * (n : ℝ) ^ ((3 - γ) / 2)) :=
  ⟨imax_le_ECn h2, clique_size h2 h3 (Eventually.of_forall (clique_size_sandwich h2))⟩

/-- **Theorem `thm:clique-size`** (law of large numbers): `|C_n| / E|C_n| → 1` in
probability, on the family of probability spaces `(Ω n, μ γ n)`. -/
theorem thm_clique_size_lln (h2 : 2 < γ) (h3 : γ < 3) :
    TendstoInProb (fun n => μ γ n) (fun n (ω : Ω n) => ((greedy ω).card : ℝ) / ECn γ n) 1 := by
  have hE := (thm_clique_size h2 h3).2.2.1
  have hpos := (imax_tendsto h2 h3).eventually_gt_atTop 0
  exact tendstoInProb_div_integral_of_lower (μ := fun n => μ γ n)
    (X := fun n (ω : Ω n) => ((greedy ω).card : ℝ)) (s := fun n => (imax γ n : ℝ))
    (fun n => integrable_config _ _) (ae_imax_le_card_greedy h2) hpos
    ((isEquivalent_iff_tendsto_one (hpos.mono fun n hn => hn.ne')).mp hE)

/-- **Theorem `thm:clique-weight`** (expectation): `W(C̄_n) ≤ E[W(C_n)]` for every `n`,
`E[W(C_n)] - W(C̄_n) = O(√(S i_max))` (`eq:clique-weight-sandwich`), and
`E[W(C_n)] ∼ W(C̄_n)`. -/
theorem thm_clique_weight (h2 : 2 < γ) (h3 : γ < 3) :
    (∀ n, Wbar γ n ≤ EWn γ n) ∧
      (fun n => EWn γ n - Wbar γ n) =O[atTop] (fun n => √(Ssum γ n * imax γ n)) ∧
      (fun n => EWn γ n) ~[atTop] (fun n => Wbar γ n) :=
  ⟨Wbar_le_EWn h2, clique_weight h2 h3 (Eventually.of_forall (clique_size_sandwich h2))
    (Eventually.of_forall (clique_weight_sandwich h2))⟩

/-- **Theorem `thm:clique-weight`** (law of large numbers): `W(C_n) / E[W(C_n)] → 1` in
probability, on the family of probability spaces `(Ω n, μ γ n)`. -/
theorem thm_clique_weight_lln (h2 : 2 < γ) (h3 : γ < 3) :
    TendstoInProb (fun n => μ γ n) (fun n (ω : Ω n) => Wt γ n (greedy ω) / EWn γ n) 1 := by
  have hW := (thm_clique_weight h2 h3).2.2
  have hpos := Wbar_pos_eventually h2 h3
  exact tendstoInProb_div_integral_of_lower (μ := fun n => μ γ n)
    (X := fun n (ω : Ω n) => Wt γ n (greedy ω)) (s := fun n => Wbar γ n)
    (fun n => integrable_config _ _) (ae_Wbar_le_Wt_greedy h2) hpos
    ((isEquivalent_iff_tendsto_one (hpos.mono fun n hn => hn.ne')).mp hW)

/-! ### Part 6: the random part `D_n` of the central clique -/

/-- `D_n = C_n \ C̄_n`, the random part of the central clique
(Section `sec:halocentralclique`). -/
noncomputable def D (γ : ℝ) (ω : Ω n) : Finset (Fin n) := greedy ω \ Cbar γ n

theorem mem_D {ω : Ω n} {j : Fin n} : j ∈ D γ ω ↔ j ∈ greedy ω ∧ j ∉ Cbar γ n :=
  Finset.mem_sdiff

theorem mem_D_iff_of_not_mem_Cbar {ω : Ω n} {j : Fin n} (hj : j ∉ Cbar γ n) :
    j ∈ D γ ω ↔ j ∈ greedy ω := by
  rw [mem_D]; exact and_iff_left hj

theorem D_subset_greedy (ω : Ω n) : D γ ω ⊆ greedy ω := Finset.sdiff_subset

theorem disjoint_D_Cbar (ω : Ω n) : Disjoint (D γ ω) (Cbar γ n) := Finset.sdiff_disjoint

/-- "The event `j ∈ D_n` is determined by the edges among the vertices `1, …, j`". -/
theorem dependsOn_mem_D (j : Fin n) :
    DependsOn (fun ω : Ω n => j ∈ D γ ω) (lowEdges j) := by
  intro ω ω' h
  have := dependsOn_mem_greedy j h
  simp only [mem_D] at this ⊢
  rw [this]

/-- Almost surely `C_n` is the disjoint union of `C̄_n` and `D_n`, so
`|D_n| = |C_n| - i_max`. -/
theorem ae_card_D (h2 : 2 < γ) (n : ℕ) :
    ∀ᵐ ω ∂(μ γ n), ((D γ ω).card : ℝ) = ((greedy ω).card : ℝ) - imax γ n := by
  filter_upwards [ae_Cbar_subset_greedy h2 n] with ω hω
  have hcard := Finset.card_sdiff_add_card_eq_card hω
  rw [card_Cbar h2 n] at hcard
  rw [D, ← hcard]; push_cast; ring

/-- Almost surely `Σ_{j ∈ D_n} w_j = W(C_n) - W(C̄_n)`. -/
theorem ae_Wt_D (h2 : 2 < γ) (n : ℕ) :
    ∀ᵐ ω ∂(μ γ n), Wt γ n (D γ ω) = Wt γ n (greedy ω) - Wbar γ n := by
  filter_upwards [ae_Cbar_subset_greedy h2 n] with ω hω
  have hsum := Finset.sum_sdiff (f := wt γ n) hω
  rw [← Wt_Cbar h2 n]
  unfold Wt D
  linarith

/-- `eq:Dn-size` (identity): `E|D_n| = E|C_n| - i_max`. -/
theorem integral_card_D (h2 : 2 < γ) (n : ℕ) :
    ∫ ω, ((D γ ω).card : ℝ) ∂(μ γ n) = ECn γ n - imax γ n := by
  rw [integral_congr_ae (ae_card_D h2 n),
    integral_sub (integrable_config _ _) (integrable_const _)]
  simp [ECn]

/-- `eq:Dn-weight` (identity): `E[Σ_{j ∈ D_n} w_j] = E[W(C_n)] - W(C̄_n)`. -/
theorem integral_Wt_D (h2 : 2 < γ) (n : ℕ) :
    ∫ ω, Wt γ n (D γ ω) ∂(μ γ n) = EWn γ n - Wbar γ n := by
  rw [integral_congr_ae (ae_Wt_D h2 n),
    integral_sub (integrable_config _ _) (integrable_const _)]
  simp [EWn]

/-- `eq:Dn-size`: `E|D_n| = E|C_n| - i_max = O(√i_max)`. -/
theorem integral_card_D_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => ∫ ω, ((D γ ω).card : ℝ) ∂(μ γ n)) =O[atTop] (fun n => √(imax γ n : ℝ)) := by
  simp only [integral_card_D h2]
  exact (thm_clique_size h2 h3).2.1

/-- `eq:Dn-weight`: `E[Σ_{j ∈ D_n} w_j] = E[W(C_n)] - W(C̄_n) = O(√(S i_max))`. -/
theorem integral_Wt_D_isBigO (h2 : 2 < γ) (h3 : γ < 3) :
    (fun n => ∫ ω, Wt γ n (D γ ω) ∂(μ γ n)) =O[atTop] (fun n => √(Ssum γ n * imax γ n)) := by
  simp only [integral_Wt_D h2]
  exact (thm_clique_weight h2 h3).2.1

end certified

/-! ### The independence property `eq:greedy-independence` -/

section independence

theorem dependsOn_adj (i j : Fin n) :
    DependsOn (fun ω : Ω n => ω ∈ {ω : Ω n | adj ω i j}) ({s(i, j)} : Set (Edge n)) := by
  intro ω ω' h
  have := h s(i, j) (Set.mem_singleton _)
  show (ω s(i, j) = true) = (ω' s(i, j) = true)
  rw [this]

/-- **The independence property of the greedy construction** (`eq:greedy-independence`),
for an arbitrary product of Bernoulli edges and with `C_n` in place of `D_n`: for `i ≠ j`,
`P[j ∈ C_n, i ∉ C_n, {i,j} ∈ E] ≤ P[j ∈ C_n] p_{ij}`. Both cases of the paper: if `i > j`
the event `j ∈ C_n` is determined by the edges among `1, …, j`, hence it is independent of
the edge `{i, j}`; if `i < j` the joint event `{j ∈ C_n, i ∉ C_n}` is independent of the edge
`{i, j}` (`dependsOn_mem_greedy_and_not`). -/
theorem greedy_independence_gen {q : Edge n → ℝ} (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1)
    {i j : Fin n} (hij : i ≠ j) :
    (bernProd q).real {ω | j ∈ greedy ω ∧ i ∉ greedy ω ∧ adj ω i j} ≤
      (bernProd q).real {ω | j ∈ greedy ω} * q s(i, j) := by
  have hadj : (bernProd q).real {ω : Ω n | adj ω i j} = q s(i, j) := prob_adj hq i j
  rcases lt_or_gt_of_ne hij with h | h
  · -- `i < j`
    have hset : {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω ∧ adj ω i j} =
        {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω} ∩ {ω : Ω n | adj ω i j} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
    rw [hset, measureReal_inter_of_dependsOn q (E := {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω}) (F := {ω : Ω n | adj ω i j})
      (dependsOn_mem_greedy_and_not h)
      (dependsOn_adj i j) disjoint_compl_left, hadj]
    exact mul_le_mul_of_nonneg_right (measureReal_mono fun ω hω => hω.1) (hq _).1
  · -- `j < i`
    have hsub : {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω ∧ adj ω i j} ⊆
        {ω : Ω n | j ∈ greedy ω} ∩ {ω : Ω n | adj ω i j} := fun ω hω => ⟨hω.1, hω.2.2⟩
    refine (measureReal_mono hsub).trans (le_of_eq ?_)
    rw [measureReal_inter_of_dependsOn q (E := {ω : Ω n | j ∈ greedy ω}) (F := {ω : Ω n | adj ω i j})
      (dependsOn_mem_greedy j) (dependsOn_adj i j)
      (Set.disjoint_singleton_right.2 (not_mem_lowEdges h)), hadj]

/-- Equality form of the case `i < j` of `eq:greedy-independence`:
`P[j ∈ C_n, i ∉ C_n, {i,j} ∈ E] = P[j ∈ C_n, i ∉ C_n] p_{ij}`. -/
theorem greedy_independence_lt {q : Edge n → ℝ} (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1)
    {i j : Fin n} (hij : i < j) :
    (bernProd q).real {ω | j ∈ greedy ω ∧ i ∉ greedy ω ∧ adj ω i j} =
      (bernProd q).real {ω | j ∈ greedy ω ∧ i ∉ greedy ω} * q s(i, j) := by
  have hadj : (bernProd q).real {ω : Ω n | adj ω i j} = q s(i, j) := prob_adj hq i j
  have hset : {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω ∧ adj ω i j} =
      {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω} ∩ {ω : Ω n | adj ω i j} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [hset, measureReal_inter_of_dependsOn q (E := {ω : Ω n | j ∈ greedy ω ∧ i ∉ greedy ω}) (F := {ω : Ω n | adj ω i j})
      (dependsOn_mem_greedy_and_not hij)
    (dependsOn_adj i j) disjoint_compl_left, hadj]

/-- Equality form of the case `i > j` of `eq:greedy-independence`:
`P[j ∈ C_n, {i,j} ∈ E] = P[j ∈ C_n] p_{ij}`. -/
theorem greedy_independence_gt {q : Edge n → ℝ} (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1)
    {i j : Fin n} (hji : j < i) :
    (bernProd q).real {ω | j ∈ greedy ω ∧ adj ω i j} =
      (bernProd q).real {ω | j ∈ greedy ω} * q s(i, j) := by
  have hadj : (bernProd q).real {ω : Ω n | adj ω i j} = q s(i, j) := prob_adj hq i j
  have hset : {ω : Ω n | j ∈ greedy ω ∧ adj ω i j} =
      {ω : Ω n | j ∈ greedy ω} ∩ {ω : Ω n | adj ω i j} := rfl
  rw [hset, measureReal_inter_of_dependsOn q (E := {ω : Ω n | j ∈ greedy ω}) (F := {ω : Ω n | adj ω i j})
      (dependsOn_mem_greedy j) (dependsOn_adj i j)
    (Set.disjoint_singleton_right.2 (not_mem_lowEdges hji)), hadj]

variable {γ : ℝ}

/-- **The independence property `eq:greedy-independence`**: for `i ≠ j`,
`P[j ∈ D_n, i ∉ C_n, {i,j} ∈ E] ≤ P[j ∈ D_n] p_{ij}`. (The paper assumes `j > i_max`; for
`j ≤ i_max` the event `j ∈ D_n` is empty and the inequality is trivial.) -/
theorem greedy_independence (γ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (μ γ n).real {ω | j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j} ≤
      (μ γ n).real {ω | j ∈ D γ ω} * pr γ n i j := by
  by_cases hj : j ∈ Cbar γ n
  · have h1 : {ω : Ω n | j ∈ D γ ω ∧ i ∉ greedy ω ∧ adj ω i j} = ∅ := by
      ext ω; simp [mem_D, hj]
    rw [h1, measureReal_empty]
    exact mul_nonneg measureReal_nonneg (pr_mem_Icc γ n i j).1
  · simp only [mem_D_iff_of_not_mem_Cbar hj]
    exact greedy_independence_gen (pe_mem_Icc γ n) hij

end independence

end GreedyClique

end ChungLuShells
