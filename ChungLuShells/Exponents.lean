/-
  Exponent algebra from "Main Shell Structure in Chung-Lu Power-Law Graphs".

  This module verifies the closed-form exponent computations used in:
  * Lemma `lemma:W` (weight of the central clique) — exponent of n and
    constant;
  * Theorem `thm:main-shells-martingale` — the recursions for the exponents of
    Γ(3-γ) and of S, and their closed forms;
  * Corollary `cor:main-shells-growth` — the growth exponent of the
    shell-size ratio.
-/
import Mathlib

open Real

namespace ChungLuShells

/-! ### Lemma `lemma:W` -/

/-- The exponent of `n` in Lemma `lemma:W`:
`ρ + (3-γ)/2 · (1-ρ) = (4-γ)/2` where `ρ = 1/(γ-1)`.
(In the paper this is the display `(2-γ²+5γ-6) / (2(γ-1)) = (4-γ)/2`.) -/
theorem lemmaW_exponent {γ : ℝ} (h : γ ≠ 1) :
    1 / (γ - 1) + (3 - γ) / 2 * (1 - 1 / (γ - 1)) = (4 - γ) / 2 := by
  have h' : γ - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

/-- The multiplicative constant in Lemma `lemma:W`:
`((γ-2)/(γ-1))^((γ-2)/2) · (γ-1)/(γ-2) = ((γ-1)/(γ-2))^((4-γ)/2)`,
for `2 < γ < 3` (real powers of a positive base). -/
theorem lemmaW_constant {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    ((γ - 2) / (γ - 1)) ^ ((γ - 2) / 2) * ((γ - 1) / (γ - 2))
      = ((γ - 1) / (γ - 2)) ^ ((4 - γ) / 2) := by
  have hd : (0:ℝ) < γ - 2 := by linarith
  have hn : (0:ℝ) < γ - 1 := by linarith
  have hx : (0:ℝ) < (γ - 1) / (γ - 2) := div_pos hn hd
  have h1 : (γ - 2) / (γ - 1) = ((γ - 1) / (γ - 2))⁻¹ := (inv_div _ _).symm
  calc ((γ - 2) / (γ - 1)) ^ ((γ - 2) / 2) * ((γ - 1) / (γ - 2))
      = ((γ - 1) / (γ - 2)) ^ (-((γ - 2) / 2)) * ((γ - 1) / (γ - 2)) ^ (1:ℝ) := by
        rw [h1, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Real.rpow_one]
    _ = ((γ - 1) / (γ - 2)) ^ (-((γ - 2) / 2) + 1) := (Real.rpow_add hx _ _).symm
    _ = ((γ - 1) / (γ - 2)) ^ ((4 - γ) / 2) := by congr 1; ring

/-! ### Theorem `thm:main-shells-martingale`: the exponent recursions

The proof of the theorem shows `E[W_{k+1}] ∼ Γ(3-γ) S^{3-γ} W_k^{γ-2}`;
writing `W_k = Γ(3-γ)^{a k} S^{b k}` (with `δ = γ-2`) this gives the
recursions `a (k+1) = 1 + δ a k` (with `a 0 = 0`) and
`b (k+1) = (1-δ) + δ · b k` (with `b 0 = 1 - δ/2`).  The theorem claims
the closed forms `a k = (1-δ^k)/(1-δ)` and `b k = 1 - δ^(k+1)/2`. -/

/-- Exponent of `Γ(3-γ)`, as a recursion. -/
noncomputable def gammaExp (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + δ * gammaExp δ k

/-- Exponent of `S`, as a recursion. -/
noncomputable def sExp (δ : ℝ) : ℕ → ℝ
  | 0 => 1 - δ / 2
  | k + 1 => (1 - δ) + δ * sExp δ k

/-- Closed form for the exponent of `Γ(3-γ)` in Theorem `thm:main-shells-martingale`:
`a k = (1 - δ^k)/(1 - δ)`. -/
theorem gammaExp_closed {δ : ℝ} (h : δ ≠ 1) (k : ℕ) :
    gammaExp δ k = (1 - δ ^ k) / (1 - δ) := by
  have h' : 1 - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  induction k with
  | zero => simp [gammaExp]
  | succ k ih =>
      rw [gammaExp, ih]
      field_simp
      ring

/-- Closed form for the exponent of `S` in Theorem `thm:main-shells-martingale`:
`b k = 1 - δ^(k+1)/2`. -/
theorem sExp_closed (δ : ℝ) (k : ℕ) :
    sExp δ k = 1 - δ ^ (k + 1) / 2 := by
  induction k with
  | zero => simp [sExp]
  | succ k ih =>
      rw [sExp, ih]
      ring

/-- The in-proof verification for the exponent of `Γ(3-γ)`:
`1 + ((1-δ^k)/(1-δ))·δ = (1-δ^(k+1))/(1-δ)`. -/
theorem gammaExp_step {δ : ℝ} (h : δ ≠ 1) (k : ℕ) :
    1 + (1 - δ ^ k) / (1 - δ) * δ = (1 - δ ^ (k + 1)) / (1 - δ) := by
  have h' : 1 - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

/-- The in-proof verification for the exponent of `S`, in the paper's
variables: `3-γ + (1 - δ^(k+1)/2)(γ-2) = 1 - δ^(k+2)/2` where `δ = γ-2`. -/
theorem sExp_step (γ : ℝ) (k : ℕ) :
    (3 - γ) + (1 - (γ - 2) ^ (k + 1) / 2) * (γ - 2)
      = 1 - (γ - 2) ^ (k + 2) / 2 := by
  ring

/-! ### Corollary `cor:main-shells-growth` -/

/-- The growth exponent of the shell-size ratio
`E|V(k+1)|/E|V(k)| = Θ(n^(δ^k(1-δ)/2))` for `k ≥ 1`: the difference of
consecutive `S`-exponents is `b k - b (k-1) = δ^k (1-δ)/2`, and it is
strictly positive for `δ ∈ (0,1)` — shells grow. -/
theorem sExp_diff_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (k : ℕ) :
    sExp δ (k + 1) - sExp δ k = δ ^ (k + 1) * (1 - δ) / 2 ∧
      0 < δ ^ (k + 1) * (1 - δ) / 2 := by
  constructor
  · rw [sExp_closed, sExp_closed]
    ring
  · have hp : (0:ℝ) < δ ^ (k + 1) := pow_pos h0 _
    have : (0:ℝ) < 1 - δ := by linarith
    positivity

end ChungLuShells
