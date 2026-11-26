/-
  The finite (non-asymptotic) Chung-Lu identities of the paper:

  * admissibility makes the `min` in `p_{ij}` superfluous
    (Remark after the definition of `G(w)`);
  * Theorem `thm:chungluloop`: in the loopful model the expected degree
    of `i` is `w_i`, the expected sum of the degrees is `S`, and as a
    consequence `E[2m] = S + (∑ w_i²)/S` (a loop adds `1` to the degree
    of its vertex but `2` to `2m`);
  * the loop-free variant: expected degree `w_i (1 - w_i/S)` and the
    bounds `S - n ≤ E[2m] ≤ S`.

  Expectations of sums of independent indicators are just sums of the
  probabilities, so these statements are sum identities over `Fin n`;
  we verify exactly those identities and bounds.
-/
import Mathlib

namespace ChungLuShells

variable {n : ℕ} (w : Fin n → ℝ)

/-- Total weight `S = ∑ w_k`. -/
def S (w : Fin n → ℝ) : ℝ := ∑ k, w k

/-- Admissibility: `max_i w_i ≤ √S`.  We use the equivalent squared
form `w_i · w_j ≤ S` for all `i, j`, which is what the paper actually
uses (`p_{ij} ≤ 1`). -/
def Admissible (w : Fin n → ℝ) : Prop := ∀ i j, w i * w j ≤ S w

/-- Under admissibility the clamp in `p_{ij} = min(w_i w_j / S, 1)` is
superfluous (Remark in the paper). -/
theorem min_superfluous (hadm : Admissible w) (hS : 0 < S w) (i j : Fin n) :
    min (w i * w j / S w) 1 = w i * w j / S w := by
  apply min_eq_left
  rw [div_le_one hS]
  exact hadm i j

/-- Theorem `thm:chungluloop`, first bullet: the expected degree of `i`
in the loopful model is `∑_j p_{ij} = w_i` (here `p_{ij} = w_i w_j / S`,
justified by `min_superfluous`). -/
theorem expected_degree_loopful (hS : 0 < S w) (i : Fin n) :
    ∑ j, w i * w j / S w = w i := by
  rw [← Finset.sum_div, ← Finset.mul_sum]
  show w i * S w / S w = w i
  rw [mul_div_assoc, div_self hS.ne', mul_one]

/-- Theorem `thm:chungluloop`, second bullet: the expected sum of the
degrees is `∑_i ∑_j p_{ij} = S` (a loop at `i` puts `i` in its own
neighborhood, so it contributes the diagonal term `p_{ii}` exactly once
to `E[deg i]`). -/
theorem expected_endpoints_loopful (hS : 0 < S w) :
    ∑ i, ∑ j, w i * w j / S w = S w := by
  have h := fun i => expected_degree_loopful w hS i
  calc ∑ i, ∑ j, w i * w j / S w = ∑ i, w i := Finset.sum_congr rfl fun i _ => h i
    _ = S w := rfl

/-- For a symmetric `f`, twice the sum over unordered pairs (`i ≤ j`)
equals the full ordered double sum plus the diagonal:
`2 ∑_{i≤j} f i j = ∑_i ∑_j f i j + ∑_i f i i`. -/
theorem two_mul_triangle_sum (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i j
      = (∑ i, ∑ j, f i j) + ∑ i, f i i := by
  have hswap : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i j
      = ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), f i j := by
    have h := Finset.sum_comm' (s := (Finset.univ : Finset (Fin n)))
      (t := fun i => Finset.univ.filter (fun j => i ≤ j))
      (t' := (Finset.univ : Finset (Fin n)))
      (s' := fun j => Finset.univ.filter (fun i => i ≤ j))
      (f := f) (fun i j => by simp)
    rw [h]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsymm j i
  have hsplit : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i j)
      + ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), f i j
      = (∑ j, f i j) + f i i := by
    intro i
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), f i j
        = (∑ j ∈ Finset.univ.filter (fun j => ¬ i ≤ j), f i j) + f i i := by
      have : Finset.univ.filter (fun j : Fin n => j ≤ i)
          = insert i (Finset.univ.filter (fun j => ¬ i ≤ j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          not_le]
        constructor
        · intro hj
          rcases eq_or_lt_of_le hj with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact h.le
          · exact h.le
      rw [this, Finset.sum_insert (by simp)]
      ring
    rw [h1, ← add_assoc, Finset.sum_filter_add_sum_filter_not]
  calc 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i j
      = (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i j)
        + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), f i j := by
        rw [← hswap]; ring
    _ = ∑ i, ((∑ j ∈ Finset.univ.filter (fun j => i ≤ j), f i j)
        + ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), f i j) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ i, ((∑ j, f i j) + f i i) := Finset.sum_congr rfl fun i _ => hsplit i
    _ = (∑ i, ∑ j, f i j) + ∑ i, f i i := Finset.sum_add_distrib

/-- Theorem `thm:chungluloop`, third bullet: `E[2m] = S + (∑ w_i²)/S`.
Here `m` counts each unordered pair at most once, loops included, so
`E[2m] = 2 ∑_{i≤j} p_{ij}`; combined with the second bullet this is the
paper's identity (the discrepancy `(∑ w_i²)/S` is the expected number of
loops, since a loop adds `2` to `2m` but only `1` to the degree sum). -/
theorem expected_two_m_loopful (hS : 0 < S w) :
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), w i * w j / S w
      = S w + (∑ i, w i * w i) / S w := by
  rw [two_mul_triangle_sum (fun i j => w i * w j / S w) (fun i j => by ring),
    expected_endpoints_loopful w hS, Finset.sum_div]

/-- Loop-free variant: the expected degree of `i` is
`∑_{j ≠ i} p_{ij} = w_i (1 - w_i / S)`. -/
theorem expected_degree_loopfree (hS : 0 < S w) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, w i * w j / S w = w i * (1 - w i / S w) := by
  have : ∑ j ∈ Finset.univ.erase i, w i * w j / S w
      = (∑ j, w i * w j / S w) - w i * w i / S w := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [this, expected_degree_loopful w hS i]
  ring

/-- Loop-free variant: `S - ∑ w_i²/S ≤ E[2m] ≤ S`; with admissibility and
`w ≥ 0` this gives the paper's `S - n ≤ E[2m] ≤ S`. -/
theorem expected_endpoints_loopfree_bounds (hw : ∀ i, 0 ≤ w i)
    (hadm : Admissible w) (hS : 0 < S w) :
    S w - n ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j / S w ∧
      ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j / S w ≤ S w := by
  have hsum : ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j / S w
      = S w - (∑ i, w i * w i) / S w := by
    calc ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j / S w
        = ∑ i, w i * (1 - w i / S w) :=
          Finset.sum_congr rfl fun i _ => expected_degree_loopfree w hS i
      _ = ∑ i, (w i - w i * w i / S w) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, w i) - ∑ i, w i * w i / S w := Finset.sum_sub_distrib _ _
      _ = S w - (∑ i, w i * w i) / S w := by rw [Finset.sum_div]; rfl
  constructor
  · rw [hsum]
    have hbound : (∑ i, w i * w i) / S w ≤ n := by
      rw [div_le_iff₀ hS]
      calc ∑ i, w i * w i ≤ ∑ _i : Fin n, S w :=
            Finset.sum_le_sum fun i _ => hadm i i
        _ = n * S w := by rw [Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    linarith
  · rw [hsum]
    have : 0 ≤ (∑ i, w i * w i) / S w :=
      div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hw i)) hS.le
    linarith

end ChungLuShells
