/-
  Assembly of the deterministic core of the proof of Theorem
  `thm:clique-size` (Appendix "Proof of Theorem~\ref{thm:clique-size}"):
  the bound on the sum `Σ_{i=i_max+1}^{n} q_i` appearing in
  `eq:exp-clique-ub`, obtained from the elementary steps of
  `ChungLuShells.CliqueSteps`.

  Conventions: vertices are the naturals `1, …, n`; `pij x ρ i j` takes real
  arguments, and a natural index `i` is cast to `ℝ`.  With `ρ = 1/(γ-1)`,
  `q_i = Π_{j=1}^{i_max} p_{ij}` and `i_max = ⌊x_n⌋`.

  The probabilistic steps (`eq:exp-clique`, `eq:clique-prob-ub`, i.e.
  `E|C_n| ≤ i_max + Σ q_i`) stay on paper.
-/
import ChungLuShells.CliqueSteps

open Real Set Finset

namespace ChungLuShells

namespace CliqueAssembly

open CliqueSteps

/-- `q_i = Π_{j=1}^{i_max} p_{ij}` (proof of Theorem `thm:clique-size`),
for a natural vertex index `i`. -/
noncomputable def qi (x ρ : ℝ) (imax i : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 imax, pij x ρ (i : ℝ) (j : ℝ)

/-- `0 ≤ p_{ij} ≤ 1` for `i, j ≥ 0`. -/
theorem pij_mem_unit (x ρ : ℝ) {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 ≤ pij x ρ i j ∧ pij x ρ i j ≤ 1 :=
  ⟨le_min (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg hi hj)) _) zero_le_one,
    min_le_right _ _⟩

/-- Proof of Theorem `thm:clique-size`, second term of `eq:exp-clique-ub`:
each `q_i` lies in `[0,1]`. -/
theorem qi_mem_unit (x ρ : ℝ) (imax i : ℕ) : 0 ≤ qi x ρ imax i ∧ qi x ρ imax i ≤ 1 := by
  unfold qi
  have h := fun j : ℕ => pij_mem_unit x ρ (Nat.cast_nonneg i) (Nat.cast_nonneg j)
  exact ⟨Finset.prod_nonneg fun j _ => (h j).1, Finset.prod_le_one₀ (fun j _ => (h j).1)
    fun j _ => (h j).2⟩

/-- Proof of Theorem `thm:clique-size`, third term of `eq:exp-clique-ub`:
for natural `6 ≤ t ≤ i_max` and `i_max ≤ x < i_max + 1`,
`q_{i_max+t} ≤ Π_{j=i_max-⌊t/4⌋}^{i_max} p_{i_max+t,j}
≤ exp(-t²/(128(γ-1) i_max))`
(the block `j ∈ [i_max-⌊t/4⌋, i_max]` gives `ij/x² ≥ 1 + t/(16 i_max)`,
the other factors are bounded by `1`). -/
theorem qi_block_bound {γ x : ℝ} {imax t : ℕ} (hγ : 1 < γ) (ht : 6 ≤ t) (hti : t ≤ imax)
    (hx1 : (imax : ℝ) ≤ x) (hx2 : x < imax + 1) :
    qi x (1 / (γ - 1)) imax (imax + t) ≤
      exp (-((t : ℝ) ^ 2 / (128 * (γ - 1) * imax))) := by
  have hρ : (0 : ℝ) ≤ 1 / (γ - 1) := by
    have : 0 < γ - 1 := by linarith
    positivity
  have ht6 : (6 : ℝ) ≤ t := by exact_mod_cast ht
  have hti' : (t : ℝ) ≤ imax := by exact_mod_cast hti
  have hi4 : (4 : ℝ) ≤ imax := by linarith
  have hxpos : 0 < x := by linarith
  have hunit := fun (i j : ℕ) => pij_mem_unit x (1 / (γ - 1)) (Nat.cast_nonneg i)
    (Nat.cast_nonneg j)
  have hcard := (block_card imax t (by omega)).2
  unfold qi
  apply q_product_bound (Finset.Icc 1 imax) (Finset.Icc (imax - t / 4) imax)
    (fun j : ℕ => pij x (1 / (γ - 1)) ((imax + t : ℕ) : ℝ) (j : ℝ)) hγ ht6 hti'
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · exact hcard
  · intro j _; exact (hunit _ _).1
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := by omega
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hipos : (0 : ℝ) < ((imax + t : ℕ) : ℝ) := by positivity
    have hdiv : ((t / 4 : ℕ) : ℝ) ≤ (t : ℝ) / 4 := Nat.cast_div_le
    have hjr : (imax : ℝ) - t / 4 ≤ j := by
      have h1 : imax ≤ j + t / 4 := by omega
      have h2 : (imax : ℝ) ≤ j + ((t / 4 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hratio := ij_div_xsq_lower hi4 ht6 hti' hx1 hx2 hjr
      (i := ((imax + t : ℕ) : ℝ)) (by push_cast; ring)
    exact pij_le_of_ratio hxpos hipos hjpos hρ (by positivity) hratio
  · intro j _; exact (hunit _ _).1
  · intro j _; exact (hunit _ _).2

/-- Proof of Theorem `thm:clique-size`, fourth term of `eq:exp-clique-ub`:
for `i ≥ 2 i_max` (i.e. `t ≥ i_max`), by monotonicity of `q_i`,
`q_i ≤ q_{2 i_max} ≤ exp(-i_max/(128(γ-1)))`. -/
theorem qi_tail_bound {γ x : ℝ} {imax i : ℕ} (hγ : 1 < γ) (h6 : 6 ≤ imax)
    (hx1 : (imax : ℝ) ≤ x) (hx2 : x < imax + 1) (hi : 2 * imax ≤ i) :
    qi x (1 / (γ - 1)) imax i ≤ exp (-((imax : ℝ) / (128 * (γ - 1)))) := by
  have hρ : (0 : ℝ) ≤ 1 / (γ - 1) := by
    have : 0 < γ - 1 := by linarith
    positivity
  have hmono : qi x (1 / (γ - 1)) imax i ≤ qi x (1 / (γ - 1)) imax (imax + imax) := by
    have h2pos : (0 : ℝ) < ((imax + imax : ℕ) : ℝ) := by
      have : 0 < imax + imax := by omega
      exact_mod_cast this
    have hle : ((imax + imax : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : imax + imax ≤ i)
    exact qi_antitoneOn x (1 / (γ - 1)) imax hρ h2pos (lt_of_lt_of_le h2pos hle) hle
  have hb := qi_block_bound (t := imax) hγ h6 le_rfl hx1 hx2
  have himax : (0 : ℝ) < imax := by exact_mod_cast (by omega : 0 < imax)
  have heq : (imax : ℝ) ^ 2 / (128 * (γ - 1) * imax) = (imax : ℝ) / (128 * (γ - 1)) := by
    have : γ - 1 ≠ 0 := by linarith
    field_simp
  rw [heq] at hb
  exact hmono.trans hb

/-- Proof of Theorem `thm:clique-size`, bound on the sum in
`eq:exp-clique-ub` (deterministic core): with `ρ = 1/(γ-1)`,
`i_max = ⌊x⌋ ≥ 6` and `n ≥ 2 i_max`, taking `t_0 = 5`,
`Σ_{i=i_max+1}^{n} q_i ≤ t_0 + √(32π(γ-1) i_max) + n exp(-i_max/(128(γ-1)))`.
The sum is split as `t ∈ [1,5]` (each `q ≤ 1`), `t ∈ [6, i_max]`
(Gaussian bound, `gauss_sum_from_six_le`, `gauss_constant`) and
`t ∈ [i_max+1, n-i_max]` (monotonicity, at most `n` terms), where
`i = i_max + t`.  Only `γ > 1` is used (the theorem assumes `γ ∈ (2,3)`). -/
theorem clique_sum_bound {γ x : ℝ} {imax n : ℕ} (hγ : 1 < γ) (hfloor : imax = ⌊x⌋₊)
    (h6 : 6 ≤ imax) (hn : 2 * imax ≤ n) :
    ∑ i ∈ Finset.Icc (imax + 1) n, qi x (1 / (γ - 1)) imax i ≤
      5 + √(32 * π * (γ - 1) * imax) + n * exp (-((imax : ℝ) / (128 * (γ - 1)))) := by
  set q := qi x (1 / (γ - 1)) imax with hq
  -- `i_max ≤ x < i_max + 1`
  have hx0 : 0 ≤ x := by
    by_contra h
    push Not at h
    have : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos h.le
    omega
  have hx1 : (imax : ℝ) ≤ x := by rw [hfloor]; exact Nat.floor_le hx0
  have hx2 : x < imax + 1 := by rw [hfloor]; exact Nat.lt_floor_add_one x
  have hg : 0 < γ - 1 := by linarith
  have himax : (0 : ℝ) < imax := by exact_mod_cast (by omega : 0 < imax)
  -- the three blocks
  have hIcc : Finset.Icc (imax + 1) n = Finset.Ioc imax n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (by omega : imax ≤ imax + 5)
    (by omega : imax + 5 ≤ n), ← Finset.sum_Ioc_consecutive _ (by omega : imax + 5 ≤ 2 * imax)
    (by omega : 2 * imax ≤ n)]
  -- second term: `t ≤ t_0 = 5`
  have hA : ∑ i ∈ Finset.Ioc imax (imax + 5), q i ≤ 5 := by
    have := Finset.sum_le_card_nsmul (Finset.Ioc imax (imax + 5)) q 1
      (fun i _ => (qi_mem_unit _ _ _ _).2)
    simpa [Nat.card_Ioc] using this
  -- third term: `6 ≤ t ≤ i_max`
  have hB : ∑ i ∈ Finset.Ioc (imax + 5) (2 * imax), q i ≤ √(32 * π * (γ - 1) * imax) := by
    have hre : ∑ i ∈ Finset.Ioc (imax + 5) (2 * imax), q i =
        ∑ t ∈ Finset.Icc 6 imax, q (imax + t) := by
      apply Finset.sum_nbij' (fun i => i - imax) (fun t => imax + t)
      · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
      · intro t ht; simp only [Finset.mem_Ioc, Finset.mem_Icc] at ht ⊢; omega
      · intro i hi; simp only [Finset.mem_Ioc] at hi; omega
      · intro t _; omega
      · intro i hi; simp only [Finset.mem_Ioc] at hi; congr 1; omega
    rw [hre]
    have hc : 0 < 128 * (γ - 1) * (imax : ℝ) := by positivity
    calc ∑ t ∈ Finset.Icc 6 imax, q (imax + t)
        ≤ ∑ t ∈ Finset.Icc 6 imax, exp (-((t : ℝ) ^ 2 / (128 * (γ - 1) * imax))) := by
          apply Finset.sum_le_sum
          intro t ht
          simp only [Finset.mem_Icc] at ht
          exact qi_block_bound hγ ht.1 ht.2 hx1 hx2
      _ ≤ √(π * (128 * (γ - 1) * imax)) / 2 := gauss_sum_from_six_le hc imax
      _ = √(32 * π * (γ - 1) * imax) := gauss_constant γ imax
  -- fourth term: `t > i_max`
  have hC : ∑ i ∈ Finset.Ioc (2 * imax) n, q i ≤
      n * exp (-((imax : ℝ) / (128 * (γ - 1)))) := by
    have := Finset.sum_le_card_nsmul (Finset.Ioc (2 * imax) n) q
      (exp (-((imax : ℝ) / (128 * (γ - 1)))))
      (fun i hi => by
        simp only [Finset.mem_Ioc] at hi
        exact qi_tail_bound hγ h6 hx1 hx2 (by omega))
    rw [nsmul_eq_mul, Nat.card_Ioc] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact_mod_cast Nat.sub_le n (2 * imax)
  linarith

/-- Proof of Theorem `thm:clique-size`, the expectation-free form of
`eq:exp-clique-ub` used in the paper: with the same hypotheses,
`i_max ≤ i_max + Σ_{i=i_max+1}^{n} q_i
≤ i_max + 5 + √(32π(γ-1) i_max) + n exp(-i_max/(128(γ-1)))`. -/
theorem clique_bound {γ x : ℝ} {imax n : ℕ} (hγ : 1 < γ) (hfloor : imax = ⌊x⌋₊)
    (h6 : 6 ≤ imax) (hn : 2 * imax ≤ n) :
    (imax : ℝ) ≤ imax + ∑ i ∈ Finset.Icc (imax + 1) n, qi x (1 / (γ - 1)) imax i ∧
      (imax : ℝ) + ∑ i ∈ Finset.Icc (imax + 1) n, qi x (1 / (γ - 1)) imax i ≤
        imax + 5 + √(32 * π * (γ - 1) * imax) +
          n * exp (-((imax : ℝ) / (128 * (γ - 1)))) := by
  have h0 : 0 ≤ ∑ i ∈ Finset.Icc (imax + 1) n, qi x (1 / (γ - 1)) imax i :=
    Finset.sum_nonneg fun i _ => (qi_mem_unit _ _ _ _).1
  have h := clique_sum_bound hγ hfloor h6 hn
  constructor <;> linarith

end CliqueAssembly

end ChungLuShells
