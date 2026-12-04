/-
Copyright (c) 2026. Released under the Apache 2.0 license (see LICENSE).

# The Chung-Lu probability space

This file builds the probabilistic foundation of the formalization: the finite probability
space of the Chung-Lu random graph (paper, Section "The model": every unordered pair `{i, j}`,
loops included, is an edge independently with probability `p_ij = min (w_i w_j / S, 1)`), the
general independence tools on it, and the first two moments of the halo of a fixed vertex set
(the probabilistic passages of the proofs of `lemma:whalo`, `lemma:whaloweight`,
`thm:central-halo-size` and `thm:central-halo-weight`).

The file has three parts.

* Part 1 (`section Bernoulli`): a product of independent Bernoulli coordinates on an arbitrary
  finite index type `ι`: the measure `bernProd q` on `ι → Bool`. Everything about independence
  is proved here, for an arbitrary family `q : ι → ℝ` of probabilities.
* Part 2 (`section Graph`): the index type is specialized to `Edge n = Sym2 (Fin n)`; adjacency,
  the induced simple graph, the halo, and the mean/variance of weighted halo sums, still for an
  arbitrary family of edge probabilities.
* Part 3 (`section ChungLu`): the Chung-Lu probabilities `pe γ n`, the measure `μ γ n`, and the
  statements in terms of `HaloAssembly.pr`, `phi`, `Hw`.

A user guide for later modules is in the module doc-string at the end of the file.
-/
import Mathlib
import ChungLuShells.HaloAssembly

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ChungLuShells

namespace CLModel

set_option linter.unusedSectionVars false

/-! ## Part 1: finite products of Bernoulli coordinates -/

section Bernoulli

/-- Clamp a real number to `[0, 1]`. Used so that `bern p` is a probability measure for every
real `p`; for `p ∈ [0, 1]` it is the identity (`clamp_of_mem`). -/
noncomputable def clamp (p : ℝ) : ℝ := max 0 (min p 1)

theorem clamp_nonneg (p : ℝ) : 0 ≤ clamp p := le_max_left _ _

theorem clamp_le_one (p : ℝ) : clamp p ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : clamp p = p := by
  unfold clamp
  rw [min_eq_left hp.2, max_eq_right hp.1]

/-- The weight that `bern p` gives to the value `b`: `p` for `true`, `1 - p` for `false`
(with `p` clamped to `[0, 1]`). -/
noncomputable def bw (p : ℝ) (b : Bool) : ℝ := if b then clamp p else 1 - clamp p

theorem bw_nonneg (p : ℝ) (b : Bool) : 0 ≤ bw p b := by
  unfold bw
  split_ifs
  · exact clamp_nonneg p
  · linarith [clamp_le_one p]

theorem bw_le_one (p : ℝ) (b : Bool) : bw p b ≤ 1 := by
  unfold bw
  split_ifs
  · exact clamp_le_one p
  · linarith [clamp_nonneg p]

@[simp] theorem bw_true (p : ℝ) : bw p true = clamp p := rfl

@[simp] theorem bw_false (p : ℝ) : bw p false = 1 - clamp p := rfl

theorem bw_true_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : bw p true = p := clamp_of_mem hp

theorem bw_false_of_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : bw p false = 1 - p := by
  rw [bw_false, clamp_of_mem hp]

/-- The Bernoulli measure on `Bool` with success probability `p` (clamped to `[0, 1]`). -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (clamp p) • Measure.dirac true + ENNReal.ofReal (1 - clamp p) • Measure.dirac false

instance (p : ℝ) : IsProbabilityMeasure (bern p) := by
  constructor
  simp only [bern, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (clamp_nonneg p) (by linarith [clamp_le_one p])]
  simp

theorem bern_singleton (p : ℝ) (b : Bool) : bern p {b} = ENNReal.ofReal (bw p b) := by
  cases b <;> simp [bern, bw]

theorem bern_real_singleton (p : ℝ) (b : Bool) : (bern p).real {b} = bw p b := by
  rw [Measure.real, bern_singleton, ENNReal.toReal_ofReal (bw_nonneg p b)]

variable {ι : Type*} [Fintype ι]

/-- The product measure on `ι → Bool` whose coordinates are independent Bernoulli variables,
the `i`-th one with success probability `q i` (clamped to `[0, 1]`). -/
noncomputable def bernProd (q : ι → ℝ) : Measure (ι → Bool) :=
  Measure.pi fun i => bern (q i)

instance (q : ι → ℝ) : IsProbabilityMeasure (bernProd q) := by
  unfold bernProd; infer_instance

variable (q : ι → ℝ)

/-! ### Measurability and integrability are automatic

The space `ι → Bool` is finite and carries the discrete sigma-algebra: every set is measurable,
every function is measurable, integrable and in every `L^p`. The lemmas below are the ones to
use (they are all immediate from the mathlib `of_discrete` / `of_finite` API). -/

/-- Every set of configurations is measurable. -/
theorem measurableSet_config (E : Set (ι → Bool)) : MeasurableSet E := .of_discrete

/-- Every function on the configuration space is measurable. -/
theorem measurable_config {β : Type*} [MeasurableSpace β] (f : (ι → Bool) → β) :
    Measurable f := .of_discrete

/-- Every real function on the configuration space is integrable. -/
theorem integrable_config (f : (ι → Bool) → ℝ) : Integrable f (bernProd q) := .of_finite

/-- Every real function on the configuration space is in `L^p`. -/
theorem memLp_config (f : (ι → Bool) → ℝ) (p : ℝ≥0∞) : MemLp f p (bernProd q) := .of_discrete

/-! ### Cylinders -/

/-- Probability of a cylinder: the coordinates in a finite set `F` take prescribed values. -/
theorem bernProd_cylinder [DecidableEq ι] (F : Finset ι) (b : ι → Bool) :
    bernProd q {ω | ∀ i ∈ F, ω i = b i} = ∏ i ∈ F, ENNReal.ofReal (bw (q i) (b i)) := by
  have hset : {ω : ι → Bool | ∀ i ∈ F, ω i = b i}
      = Set.pi Set.univ (fun i => if i ∈ F then ({b i} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · trivial
    · intro h i hi
      have := h i
      simpa [hi] using this
  rw [hset, bernProd, Measure.pi_pi]
  have : ∀ i, bern (q i) (if i ∈ F then ({b i} : Set Bool) else Set.univ)
      = if i ∈ F then ENNReal.ofReal (bw (q i) (b i)) else 1 := by
    intro i
    split_ifs
    · exact bern_singleton _ _
    · exact measure_univ
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Real version of `bernProd_cylinder`. -/
theorem bernProd_real_cylinder [DecidableEq ι] (F : Finset ι) (b : ι → Bool) :
    (bernProd q).real {ω | ∀ i ∈ F, ω i = b i} = ∏ i ∈ F, bw (q i) (b i) := by
  rw [Measure.real, bernProd_cylinder, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (bw_nonneg _ _)

/-- Probability of a single configuration. -/
theorem bernProd_real_singleton [DecidableEq ι] (ω₀ : ι → Bool) :
    (bernProd q).real {ω₀} = ∏ i, bw (q i) (ω₀ i) := by
  rw [← bernProd_real_cylinder q Finset.univ ω₀]
  congr 1
  ext ω
  simp [funext_iff]

/-- Expectation as a finite sum over configurations. -/
theorem integral_bernProd [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    ∫ ω, f ω ∂(bernProd q) = ∑ ω, (∏ i, bw (q i) (ω i)) * f ω := by
  rw [integral_fintype (integrable_config q f)]
  exact Finset.sum_congr rfl fun ω _ => by rw [bernProd_real_singleton, smul_eq_mul]

variable {q}

/-- The coordinate `i` is `true` with probability `q i`. -/
theorem bernProd_real_coord_true (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (bernProd q).real {ω | ω i = true} = q i := by
  classical
  have := bernProd_real_cylinder q {i} (fun _ => true)
  simpa [clamp_of_mem (hq i)] using this

/-- The coordinate `i` is `false` with probability `1 - q i`. -/
theorem bernProd_real_coord_false (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (bernProd q).real {ω | ω i = false} = 1 - q i := by
  classical
  have := bernProd_real_cylinder q {i} (fun _ => false)
  simpa [clamp_of_mem (hq i)] using this

/-- All the coordinates in `F` are `false` with probability `∏ i ∈ F, (1 - q i)`
("no edge of `F` is present"). -/
theorem bernProd_real_all_false (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (F : Finset ι) :
    (bernProd q).real {ω | ∀ i ∈ F, ω i = false} = ∏ i ∈ F, (1 - q i) := by
  classical
  rw [bernProd_real_cylinder q F (fun _ => false)]
  exact Finset.prod_congr rfl fun i _ => bw_false_of_mem (hq i)

/-- All the coordinates in `F` are `true` with probability `∏ i ∈ F, q i`
("all the edges of `F` are present"). -/
theorem bernProd_real_all_true (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (F : Finset ι) :
    (bernProd q).real {ω | ∀ i ∈ F, ω i = true} = ∏ i ∈ F, q i := by
  classical
  rw [bernProd_real_cylinder q F (fun _ => true)]
  exact Finset.prod_congr rfl fun i _ => bw_true_of_mem (hq i)

/-- Some coordinate in `F` is `true` with probability `1 - ∏ i ∈ F, (1 - q i)`
("some edge of `F` is present"). -/
theorem bernProd_real_exists_true (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (F : Finset ι) :
    (bernProd q).real {ω | ∃ i ∈ F, ω i = true} = 1 - ∏ i ∈ F, (1 - q i) := by
  rw [← bernProd_real_all_false hq F]
  have : {ω : ι → Bool | ∃ i ∈ F, ω i = true} = {ω | ∀ i ∈ F, ω i = false}ᶜ := by
    ext ω; simp
  rw [this, measureReal_compl (measurableSet_config _), probReal_univ]

/-- A coordinate with `q i = 1` is `false` with probability zero. -/
theorem bernProd_coord_false_of_eq_one {i : ι} (hi : q i = 1) :
    bernProd q {ω | ω i = false} = 0 := by
  classical
  have := bernProd_cylinder q {i} (fun _ => false)
  simpa [hi, clamp] using this

/-- A coordinate with `q i = 1` is `true` almost surely (a "guaranteed" edge). -/
theorem ae_coord_true_of_eq_one {i : ι} (hi : q i = 1) :
    ∀ᵐ ω ∂(bernProd q), ω i = true := by
  rw [ae_iff]
  simpa using bernProd_coord_false_of_eq_one hi

/-- A coordinate with `q i = 0` is `false` almost surely. -/
theorem ae_coord_false_of_eq_zero {i : ι} (hi : q i = 0) :
    ∀ᵐ ω ∂(bernProd q), ω i = false := by
  classical
  rw [ae_iff]
  have := bernProd_cylinder q {i} (fun _ => true)
  simpa [hi, clamp] using this

/-! ### Independence -/

variable (q) in
/-- The coordinate maps are mutually independent. -/
theorem iIndepFun_coord : iIndepFun (fun (i : ι) (ω : ι → Bool) => ω i) (bernProd q) :=
  iIndepFun_pi (X := fun _ (b : Bool) => b) fun _ => measurable_id.aemeasurable

/-- Composition preserves "depends only on the coordinates in `A`". -/
theorem _root_.DependsOn.comp' {ι : Type*} {α : ι → Type*} {β γ : Type*}
    {f : (Π i, α i) → β} {A : Set ι} (hf : DependsOn f A) (g : β → γ) :
    DependsOn (g ∘ f) A := fun _ _ h => congrArg g (hf h)

/-- If `f` depends only on the coordinates in `A`, so does every event `{f ∈ s}`. -/
theorem dependsOn_mem_preimage {β : Type*} {f : (ι → Bool) → β} {A : Set ι}
    (hf : DependsOn f A) (s : Set β) : DependsOn (fun ω => ω ∈ f ⁻¹' s) A :=
  fun _ _ h => by simp only [Set.mem_preimage, hf h]

/-- The event "coordinate `i` has value `b`" depends only on the coordinate `i`. -/
theorem dependsOn_coord (i : ι) : DependsOn (fun ω : ι → Bool => ω i) {i} :=
  fun _ _ h => h i rfl

theorem dependsOn_mem_compl {E : Set (ι → Bool)} {A : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) : DependsOn (fun ω => ω ∈ Eᶜ) A :=
  fun _ _ h => by simp only [Set.mem_compl_iff, hE h]

theorem dependsOn_mem_inter {E F : Set (ι → Bool)} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hF : DependsOn (fun ω => ω ∈ F) B) :
    DependsOn (fun ω => ω ∈ E ∩ F) (A ∪ B) :=
  fun _ _ h => by
    simp only [Set.mem_inter_iff, hE fun i hi => h i (Or.inl hi), hF fun i hi => h i (Or.inr hi)]

theorem dependsOn_mem_union {E F : Set (ι → Bool)} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hF : DependsOn (fun ω => ω ∈ F) B) :
    DependsOn (fun ω => ω ∈ E ∪ F) (A ∪ B) :=
  fun _ _ h => by
    simp only [Set.mem_union, hE fun i hi => h i (Or.inl hi), hF fun i hi => h i (Or.inr hi)]

theorem dependsOn_mem_biInter {κ : Type*} {E : κ → Set (ι → Bool)} {A : κ → Set ι}
    (S : Set κ) (hE : ∀ k ∈ S, DependsOn (fun ω => ω ∈ E k) (A k)) :
    DependsOn (fun ω => ω ∈ ⋂ k ∈ S, E k) (⋃ k ∈ S, A k) :=
  fun _ _ h => by
    simp only [Set.mem_iInter]
    exact propext (forall₂_congr fun k hk =>
      (hE k hk fun i hi => h i (Set.mem_biUnion hk hi)).to_iff)

/-- The pair of two functions depends on the union of the two coordinate sets. -/
theorem dependsOn_prodMk {β β' : Type*} {f : (ι → Bool) → β} {g : (ι → Bool) → β'}
    {A B : Set ι} (hf : DependsOn f A) (hg : DependsOn g B) :
    DependsOn (fun ω => (f ω, g ω)) (A ∪ B) :=
  fun _ _ h => by
    simp only [hf fun i hi => h i (Or.inl hi), hg fun i hi => h i (Or.inr hi)]

/-- The cylinder "the coordinates in `A` agree with `a`" depends only on `A`. This is the shape
of the event "the exploration history is `a`". -/
theorem dependsOn_mem_cylinder (A : Set ι) (a : ι → Bool) :
    DependsOn (fun ω : ι → Bool => ω ∈ {ω : ι → Bool | ∀ i ∈ A, ω i = a i}) A :=
  fun x y h => by
    simp only [Set.mem_ofPred_eq]
    exact propext (forall₂_congr fun i hi => by rw [h i hi])

variable (q) in
/-- KEY LEMMA. Two random variables that depend on disjoint sets of coordinates are
independent. -/
theorem indepFun_of_dependsOn {β β' : Type*} [MeasurableSpace β] [MeasurableSpace β']
    {f : (ι → Bool) → β} {g : (ι → Bool) → β'} {A B : Set ι}
    (hf : DependsOn f A) (hg : DependsOn g B) (hAB : Disjoint A B) :
    IndepFun f g (bernProd q) := by
  classical
  set S : Finset ι := A.toFinset
  set T : Finset ι := B.toFinset
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    exact Set.disjoint_left.1 hAB (Set.mem_toFinset.1 hiS) (Set.mem_toFinset.1 hiT)
  have h := (iIndepFun_coord q).indepFun_finset S T hST (fun i => measurable_config _)
  let ext : (U : Finset ι) → (U → Bool) → (ι → Bool) :=
    fun U x i => if hi : i ∈ U then x ⟨i, hi⟩ else false
  have h' := h.comp (φ := f ∘ ext S) (ψ := g ∘ ext T) .of_discrete .of_discrete
  have hf' : f = (f ∘ ext S) ∘ (fun (a : ι → Bool) (i : S) => a i) := by
    funext ω
    refine hf fun i hi => ?_
    have : i ∈ S := Set.mem_toFinset.2 hi
    simp [ext, this]
  have hg' : g = (g ∘ ext T) ∘ (fun (a : ι → Bool) (i : T) => a i) := by
    funext ω
    refine hg fun i hi => ?_
    have : i ∈ T := Set.mem_toFinset.2 hi
    simp [ext, this]
  rw [hf', hg']
  exact h'

variable (q) in
/-- Two events that depend on disjoint sets of coordinates are independent (product form). -/
theorem measure_inter_of_dependsOn {E F : Set (ι → Bool)} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hF : DependsOn (fun ω => ω ∈ F) B)
    (hAB : Disjoint A B) :
    bernProd q (E ∩ F) = bernProd q E * bernProd q F := by
  have h := indepFun_of_dependsOn q hE hF hAB
  have := h.measure_inter_preimage_eq_mul {True} {True} .of_discrete .of_discrete
  have hE' : (fun ω => ω ∈ E) ⁻¹' {True} = E := by ext ω; simp
  have hF' : (fun ω => ω ∈ F) ⁻¹' {True} = F := by ext ω; simp
  rwa [hE', hF'] at this

variable (q) in
/-- Real version of `measure_inter_of_dependsOn`. -/
theorem measureReal_inter_of_dependsOn {E F : Set (ι → Bool)} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hF : DependsOn (fun ω => ω ∈ F) B)
    (hAB : Disjoint A B) :
    (bernProd q).real (E ∩ F) = (bernProd q).real E * (bernProd q).real F := by
  simp only [Measure.real, measure_inter_of_dependsOn q hE hF hAB, ENNReal.toReal_mul]

variable (q) in
/-- Two events that depend on disjoint sets of coordinates are independent (`IndepSet` form). -/
theorem indepSet_of_dependsOn {E F : Set (ι → Bool)} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hF : DependsOn (fun ω => ω ∈ F) B)
    (hAB : Disjoint A B) : IndepSet E F (bernProd q) :=
  (indepSet_iff_measure_inter_eq_mul (measurableSet_config E) (measurableSet_config F) _).2
    (measure_inter_of_dependsOn q hE hF hAB)

variable (q) in
/-- KEY LEMMA, family version. A family of random variables depending on pairwise disjoint sets
of coordinates is mutually independent. -/
theorem iIndepFun_of_dependsOn {κ : Type*} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {f : ∀ k, (ι → Bool) → β k} {A : κ → Set ι}
    (hf : ∀ k, DependsOn (f k) (A k)) (hA : Pairwise fun k l => Disjoint (A k) (A l)) :
    iIndepFun f (bernProd q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert k S hk ih =>
    intro H
    rw [Finset.set_biInter_insert, Finset.prod_insert hk,
      ← ih fun i hi => H i (Finset.mem_insert_of_mem hi)]
    refine measure_inter_of_dependsOn q (A := A k) (B := ⋃ l ∈ (S : Set κ), A l)
      (dependsOn_mem_preimage (hf k) _) ?_ ?_
    · exact dependsOn_mem_biInter (S : Set κ) fun l _ => dependsOn_mem_preimage (hf l) _
    · rw [Set.disjoint_iUnion₂_right]
      intro l hl
      exact hA (fun h => hk (h ▸ hl))

/-! ### Conditioning on explored coordinates

If `E` is an event that depends only on the coordinates in `A` (think of `A` as the set of
edges already explored, and of `E` as an exploration history), then conditioning on `E` does
not change the joint law of the coordinates outside `A`: every event depending on coordinates
disjoint from `A` keeps its probability, and families depending on pairwise disjoint sets of
unexplored coordinates stay independent. -/

variable (q) in
/-- Conditioning on an event that depends on `A` does not change the probability of an event
that depends on a set of coordinates disjoint from `A`: `P[F | E] = P[F]`. -/
theorem cond_apply_of_dependsOn {E F : Set (ι → Bool)} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hF : DependsOn (fun ω => ω ∈ F) B)
    (hAB : Disjoint A B) (hE0 : bernProd q E ≠ 0) :
    (bernProd q)[F | E] = bernProd q F := by
  rw [cond_apply (measurableSet_config E), measure_inter_of_dependsOn q hE hF hAB, ← mul_assoc,
    ENNReal.inv_mul_cancel hE0 (measure_ne_top _ _), one_mul]

variable (q) in
/-- Conditioning on an event that depends on `A` does not change the law of a random variable
that depends on a set of coordinates disjoint from `A`. -/
theorem map_cond_of_dependsOn {β : Type*} [MeasurableSpace β] {E : Set (ι → Bool)}
    {f : (ι → Bool) → β} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hf : DependsOn f B)
    (hAB : Disjoint A B) (hE0 : bernProd q E ≠ 0) :
    ((bernProd q)[|E]).map f = (bernProd q).map f := by
  ext s hs
  rw [Measure.map_apply (measurable_config f) hs, Measure.map_apply (measurable_config f) hs]
  exact cond_apply_of_dependsOn q hE (dependsOn_mem_preimage hf s) hAB hE0

variable (q) in
/-- Conditioning on an event that depends on `A` does not change the expectation of a random
variable that depends on a set of coordinates disjoint from `A`. -/
theorem integral_cond_of_dependsOn {E : Set (ι → Bool)}
    {f : (ι → Bool) → ℝ} {A B : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hf : DependsOn f B)
    (hAB : Disjoint A B) (hE0 : bernProd q E ≠ 0) :
    ∫ ω, f ω ∂((bernProd q)[|E]) = ∫ ω, f ω ∂(bernProd q) := by
  have h1 : ∫ ω, f ω ∂((bernProd q)[|E]) = ∫ x, x ∂(((bernProd q)[|E]).map f) :=
    (integral_map (measurable_config f).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  have h2 : ∫ ω, f ω ∂(bernProd q) = ∫ x, x ∂((bernProd q).map f) :=
    (integral_map (measurable_config f).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [h1, h2, map_cond_of_dependsOn q hE hf hAB hE0]

variable (q) in
/-- After conditioning on an event that depends on `A`, a family of random variables depending
on pairwise disjoint sets of coordinates, all disjoint from `A`, is still mutually independent
(and each member keeps its law, by `map_cond_of_dependsOn`). -/
theorem iIndepFun_cond_of_dependsOn {κ : Type*} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {E : Set (ι → Bool)} {f : ∀ k, (ι → Bool) → β k} {A : Set ι} {B : κ → Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hf : ∀ k, DependsOn (f k) (B k))
    (hB : Pairwise fun k l => Disjoint (B k) (B l)) (hAB : ∀ k, Disjoint A (B k))
    (hE0 : bernProd q E ≠ 0) :
    iIndepFun f ((bernProd q)[|E]) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hind := (iIndepFun_of_dependsOn q hf hB).measure_inter_preimage_eq_mul S hsets
  have h1 : (bernProd q)[⋂ k ∈ S, f k ⁻¹' sets k | E] = bernProd q (⋂ k ∈ S, f k ⁻¹' sets k) := by
    refine cond_apply_of_dependsOn q hE (B := ⋃ k ∈ (S : Set κ), B k)
      (dependsOn_mem_biInter (S : Set κ) fun l _ => dependsOn_mem_preimage (hf l) _) ?_ hE0
    rw [Set.disjoint_iUnion₂_right]
    exact fun k _ => hAB k
  rw [h1, hind]
  exact Finset.prod_congr rfl fun k _ =>
    (cond_apply_of_dependsOn q hE (dependsOn_mem_preimage (hf k) _) (hAB k) hE0).symm

/-- The coordinates outside `A` are still mutually independent Bernoulli variables after
conditioning on an event that depends only on `A`. -/
theorem iIndepFun_coord_cond {E : Set (ι → Bool)} {A : Set ι}
    (hE : DependsOn (fun ω => ω ∈ E) A) (hE0 : bernProd q E ≠ 0) :
    iIndepFun (fun (i : {i // i ∉ A}) (ω : ι → Bool) => ω i) ((bernProd q)[|E]) := by
  refine iIndepFun_cond_of_dependsOn q hE (B := fun i => {(i : ι)})
    (fun i => dependsOn_coord (i : ι)) ?_ (fun i => ?_) hE0
  · intro i j hij
    simpa using fun h => hij (Subtype.ext h)
  · simpa using i.2

/-- After conditioning on an event that depends only on `A`, a coordinate `i ∉ A` is still
`true` with probability `q i`. -/
theorem cond_real_coord_true (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) {E : Set (ι → Bool)}
    {A : Set ι} (hE : DependsOn (fun ω => ω ∈ E) A) (hE0 : bernProd q E ≠ 0) {i : ι}
    (hi : i ∉ A) : ((bernProd q)[|E]).real {ω | ω i = true} = q i := by
  rw [Measure.real, cond_apply_of_dependsOn q hE (F := {ω | ω i = true})
    (dependsOn_mem_preimage (dependsOn_coord i) {true}) (by simpa using hi) hE0]
  exact bernProd_real_coord_true hq i

end Bernoulli

/-! ## Part 2: random graphs with independent edges, and the halo -/

section Graph

/-- The potential edges on the vertex set `Fin n`: unordered pairs, loops included (as in the
paper, loops are allowed and irrelevant). -/
abbrev Edge (n : ℕ) := Sym2 (Fin n)

/-- The sample space: a configuration tells, for every potential edge, whether it is present. -/
abbrev Ω (n : ℕ) := Edge n → Bool

variable {n : ℕ}

/-- `adj ω u v`: the edge `{u, v}` is present in the configuration `ω`. -/
def adj (ω : Ω n) (u v : Fin n) : Prop := ω s(u, v) = true

instance (ω : Ω n) : DecidableRel (adj ω) :=
  fun u v => inferInstanceAs (Decidable (ω s(u, v) = true))

theorem adj_iff {ω : Ω n} {u v : Fin n} : adj ω u v ↔ ω s(u, v) = true := Iff.rfl

theorem adj_comm {ω : Ω n} {u v : Fin n} : adj ω u v ↔ adj ω v u := by
  rw [adj, adj, Sym2.eq_swap]

theorem adj_symm {ω : Ω n} {u v : Fin n} (h : adj ω u v) : adj ω v u := adj_comm.1 h

/-- The simple graph induced by a configuration (loops are dropped). -/
def graph (ω : Ω n) : SimpleGraph (Fin n) := SimpleGraph.fromRel (adj ω)

theorem graph_adj {ω : Ω n} {u v : Fin n} : (graph ω).Adj u v ↔ u ≠ v ∧ adj ω u v := by
  simp only [graph, SimpleGraph.fromRel_adj, adj_comm (u := v) (v := u), or_self]

instance (ω : Ω n) : DecidableRel (graph ω).Adj :=
  fun _ _ => decidable_of_iff _ graph_adj.symm

/-- The halo `∂X` of a vertex set `X` (paper, Section "Definitions and notations"): the vertices
outside `X` adjacent to some vertex of `X`. -/
def halo (ω : Ω n) (X : Finset (Fin n)) : Finset (Fin n) :=
  Xᶜ.filter fun v => ∃ u ∈ X, adj ω u v

theorem mem_halo {ω : Ω n} {X : Finset (Fin n)} {v : Fin n} :
    v ∈ halo ω X ↔ v ∉ X ∧ ∃ u ∈ X, adj ω u v := by
  simp [halo]

theorem mem_halo_iff_graph {ω : Ω n} {X : Finset (Fin n)} {v : Fin n} :
    v ∈ halo ω X ↔ v ∉ X ∧ ∃ u ∈ X, (graph ω).Adj u v := by
  rw [mem_halo]
  refine and_congr_right fun hv => exists_congr fun u => and_congr_right fun hu => ?_
  rw [graph_adj]
  exact ⟨fun h => ⟨fun huv => hv (huv ▸ hu), h⟩, fun h => h.2⟩

theorem halo_subset_compl (ω : Ω n) (X : Finset (Fin n)) : halo ω X ⊆ Xᶜ :=
  Finset.filter_subset _ _

theorem disjoint_halo (ω : Ω n) (X : Finset (Fin n)) : Disjoint (halo ω X) X :=
  Finset.disjoint_left.2 fun _ hv => (mem_halo.1 hv).1

/-- The edges joining `v` to `X`. -/
def star (X : Finset (Fin n)) (v : Fin n) : Finset (Edge n) := X.image fun u => s(u, v)

/-- The set of edges that decide whether `v ∈ ∂X`: the edges joining `v` to `X` when `v ∉ X`,
and nothing when `v ∈ X`. For distinct `v` these sets are pairwise disjoint (`disjoint_cut`). -/
def cut (X : Finset (Fin n)) (v : Fin n) : Set (Edge n) := {e | v ∉ X ∧ ∃ u ∈ X, e = s(u, v)}

/-- The edges between `X` and its complement: the set of edges that decide the halo `∂X`. -/
def boundaryEdges (X : Finset (Fin n)) : Set (Edge n) := {e | ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)}

theorem cut_subset_boundaryEdges (X : Finset (Fin n)) (v : Fin n) :
    cut X v ⊆ boundaryEdges X := fun _ ⟨hv, u, hu, he⟩ => ⟨u, hu, v, hv, he⟩

theorem coe_star {X : Finset (Fin n)} {v : Fin n} (hv : v ∉ X) :
    (star X v : Set (Edge n)) = cut X v := by
  ext e
  simp only [star, Finset.coe_image, Set.mem_image, Finset.mem_coe, cut, Set.mem_ofPred_eq, hv,
    not_false_eq_true, true_and]
  exact exists_congr fun u => and_congr_right fun _ => eq_comm

theorem disjoint_cut (X : Finset (Fin n)) :
    Pairwise fun v v' => Disjoint (cut X v) (cut X v') := by
  intro v v' hne
  rw [Set.disjoint_left]
  rintro e ⟨_, u, hu, rfl⟩ ⟨hv', u', _, h⟩
  rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hne h2
  · exact hv' (h1 ▸ hu)

/-- The event `v ∈ ∂X` depends only on the edges joining `v` to `X`. -/
theorem dependsOn_mem_halo (X : Finset (Fin n)) (v : Fin n) :
    DependsOn (fun ω : Ω n => v ∈ halo ω X) (cut X v) := by
  intro x y h
  simp only [mem_halo]
  refine propext (and_congr_right fun hv => exists_congr fun u => and_congr_right fun hu => ?_)
  rw [adj, adj, h _ ⟨hv, u, hu, rfl⟩]

/-- The halo `∂X` depends only on the edges between `X` and its complement. -/
theorem dependsOn_halo (X : Finset (Fin n)) :
    DependsOn (fun ω : Ω n => halo ω X) (boundaryEdges X) := by
  intro x y h
  ext v
  exact ((dependsOn_mem_halo X v) fun e he => h e (cut_subset_boundaryEdges X v he)).to_iff

/-- The indicator of the event `v ∈ ∂X`, as a real number. -/
def haloInd (ω : Ω n) (X : Finset (Fin n)) (v : Fin n) : ℝ := if v ∈ halo ω X then 1 else 0

theorem haloInd_nonneg (ω : Ω n) (X : Finset (Fin n)) (v : Fin n) : 0 ≤ haloInd ω X v := by
  unfold haloInd; split_ifs <;> norm_num

theorem haloInd_le_one (ω : Ω n) (X : Finset (Fin n)) (v : Fin n) : haloInd ω X v ≤ 1 := by
  unfold haloInd; split_ifs <;> norm_num

theorem haloInd_sq (ω : Ω n) (X : Finset (Fin n)) (v : Fin n) :
    haloInd ω X v ^ 2 = haloInd ω X v := by
  unfold haloInd; split_ifs <;> norm_num

theorem haloInd_of_mem {ω : Ω n} {X : Finset (Fin n)} {v : Fin n} (hv : v ∈ X) :
    haloInd ω X v = 0 := by
  simp [haloInd, mem_halo, hv]

theorem dependsOn_haloInd (X : Finset (Fin n)) (v : Fin n) :
    DependsOn (fun ω : Ω n => haloInd ω X v) (cut X v) :=
  fun _ _ h => by
    have := dependsOn_mem_halo X v h
    simp only [haloInd, this]

/-- The weighted halo sum `∑_{v ∈ I} c_v 1[v ∈ ∂X]`. With `I = Xᶜ` and `c = 1` it is `|∂X|`
(`card_halo_eq`), with `c = w` it is `W(∂X)` (`sum_halo_eq`); the paper's term `B` in the proof
of `thm:central-halo-size` is the case `I = {i | i > h_n}`, `c = 1`. -/
def haloSum (c : Fin n → ℝ) (I X : Finset (Fin n)) (ω : Ω n) : ℝ :=
  ∑ v ∈ I, c v * haloInd ω X v

/-- A sum over the halo is a weighted halo sum over the complement of `X`. -/
theorem sum_halo_eq (f : Fin n → ℝ) (ω : Ω n) (X : Finset (Fin n)) :
    ∑ x ∈ halo ω X, f x = haloSum f Xᶜ X ω := by
  have h : halo ω X = Xᶜ.filter (· ∈ halo ω X) := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (halo_subset_compl ω X)]
  conv_lhs => rw [h]
  rw [Finset.sum_filter, haloSum]
  exact Finset.sum_congr rfl fun v _ => by unfold haloInd; split_ifs <;> simp

/-- `|∂X|` is the weighted halo sum with unit coefficients. -/
theorem card_halo_eq (ω : Ω n) (X : Finset (Fin n)) :
    ((halo ω X).card : ℝ) = haloSum (fun _ => 1) Xᶜ X ω := by
  rw [← sum_halo_eq]; simp

theorem dependsOn_haloSum (c : Fin n → ℝ) (I X : Finset (Fin n)) :
    DependsOn (haloSum c I X) (boundaryEdges X) := by
  intro x y h
  unfold haloSum
  refine Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (c v * ·)
    (dependsOn_haloInd X v fun e he => h e (cut_subset_boundaryEdges X v he))

/-- The probability that `v ∈ ∂X` (for `v ∉ X`) under edge probabilities `q`:
`1 - ∏_{u ∈ X} (1 - q_{uv})`. -/
noncomputable def haloProb (q : Edge n → ℝ) (X : Finset (Fin n)) (v : Fin n) : ℝ :=
  1 - ∏ u ∈ X, (1 - q s(u, v))

variable {q : Edge n → ℝ}

theorem haloProb_nonneg (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (X : Finset (Fin n)) (v : Fin n) :
    0 ≤ haloProb q X v := by
  have : ∏ u ∈ X, (1 - q s(u, v)) ≤ 1 :=
    Finset.prod_le_one₀ (fun u _ => by linarith [(hq s(u, v)).2])
      (fun u _ => by linarith [(hq s(u, v)).1])
  unfold haloProb; linarith

theorem haloProb_le_one (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (X : Finset (Fin n)) (v : Fin n) :
    haloProb q X v ≤ 1 := by
  have : 0 ≤ ∏ u ∈ X, (1 - q s(u, v)) :=
    Finset.prod_nonneg fun u _ => by linarith [(hq s(u, v)).2]
  unfold haloProb; linarith

/-- The edge `{u, v}` is present with probability `q s(u, v)`. -/
theorem prob_adj (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (u v : Fin n) :
    (bernProd q).real {ω | adj ω u v} = q s(u, v) :=
  bernProd_real_coord_true hq s(u, v)

/-- An edge of probability one is present almost surely. -/
theorem ae_adj_of_eq_one {u v : Fin n} (h : q s(u, v) = 1) :
    ∀ᵐ ω ∂(bernProd q), adj ω u v :=
  ae_coord_true_of_eq_one h

/-- "By the independence of the edges, `P[v ∈ ∂X] = 1 - ∏_{u ∈ X} (1 - p_{uv})`"
(proof of `lemma:whalo`, Step 2), for arbitrary independent edge probabilities. -/
theorem prob_mem_halo (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) {X : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ X) : (bernProd q).real {ω | v ∈ halo ω X} = haloProb q X v := by
  have hset : {ω : Ω n | v ∈ halo ω X} = {ω | ∃ e ∈ star X v, ω e = true} := by
    ext ω
    simp [mem_halo, hv, star, adj]
  rw [hset, bernProd_real_exists_true hq, haloProb, star,
    Finset.prod_image fun a _ b _ h => Sym2.congr_left.1 h]

/-- The indicators `1[v ∈ ∂X]` are mutually independent: "they involve disjoint sets of edges"
(proof of `thm:central-halo-size`, the term `B`). The family is indexed by all vertices; for
`v ∈ X` the indicator is constantly zero. -/
theorem iIndepFun_haloInd (q : Edge n → ℝ) (X : Finset (Fin n)) :
    iIndepFun (fun (v : Fin n) (ω : Ω n) => haloInd ω X v) (bernProd q) :=
  iIndepFun_of_dependsOn q (dependsOn_haloInd X) (disjoint_cut X)

/-- The events `v ∈ ∂X` are mutually independent (Boolean-valued form). -/
theorem iIndepFun_mem_halo (q : Edge n → ℝ) (X : Finset (Fin n)) :
    iIndepFun (fun (v : Fin n) (ω : Ω n) => decide (v ∈ halo ω X)) (bernProd q) :=
  iIndepFun_of_dependsOn q
    (fun v _ _ h => decide_eq_decide.2 (dependsOn_mem_halo X v h).to_iff) (disjoint_cut X)

/-- The scaled indicators `c_v 1[v ∈ ∂X]` are mutually independent. -/
theorem iIndepFun_smul_haloInd (q : Edge n → ℝ) (c : Fin n → ℝ) (X : Finset (Fin n)) :
    iIndepFun (fun (v : Fin n) (ω : Ω n) => c v * haloInd ω X v) (bernProd q) :=
  iIndepFun_of_dependsOn q (fun v => (dependsOn_haloInd X v).comp' fun x => c v * x)
    (disjoint_cut X)

/-- Mean of an indicator: `E 1[v ∈ ∂X] = P[v ∈ ∂X]`. -/
theorem integral_haloInd (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) {X : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ X) : ∫ ω, haloInd ω X v ∂(bernProd q) = haloProb q X v := by
  have h : (fun ω : Ω n => haloInd ω X v)
      = Set.indicator {ω : Ω n | v ∈ halo ω X} (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases hω : v ∈ halo ω X <;> simp [haloInd, Set.indicator, hω]
  rw [h, integral_indicator_const _ (measurableSet_config _), prob_mem_halo hq hv]
  simp

/-- Mean of a weighted halo sum: `E ∑_{v ∈ I} c_v 1[v ∈ ∂X] = ∑_{v ∈ I} c_v P[v ∈ ∂X]`, for
`I` disjoint from `X`. This is "`E|∂X| = ∑_{v ∉ X} P[v ∈ ∂X]`" of `lemma:whalo`, in general. -/
theorem integral_haloSum (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (c : Fin n → ℝ)
    {I X : Finset (Fin n)} (hI : Disjoint I X) :
    ∫ ω, haloSum c I X ω ∂(bernProd q) = ∑ v ∈ I, c v * haloProb q X v := by
  unfold haloSum
  rw [integral_finsetSum _ fun v _ => integrable_config q _]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [integral_const_mul, integral_haloInd hq (Finset.disjoint_left.1 hI hv)]

/-- Variance of a scaled indicator. -/
theorem variance_smul_haloInd (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) {X : Finset (Fin n)}
    {v : Fin n} (hv : v ∉ X) :
    variance (fun ω : Ω n => c * haloInd ω X v) (bernProd q)
      = c ^ 2 * (haloProb q X v * (1 - haloProb q X v)) := by
  rw [variance_eq_sub (memLp_config q _ 2)]
  have h2 : ((fun ω : Ω n => c * haloInd ω X v) ^ 2)
      = fun ω : Ω n => c ^ 2 * haloInd ω X v := by
    funext ω
    simp only [Pi.pow_apply, mul_pow, haloInd_sq]
  rw [h2, integral_const_mul, integral_const_mul, integral_haloInd hq hv]
  ring

/-- Variance of a weighted halo sum, for `I` disjoint from `X`:
`Var(∑_{v ∈ I} c_v 1[v ∈ ∂X]) = ∑_{v ∈ I} c_v² p_v (1 - p_v)` with `p_v = P[v ∈ ∂X]`
("`Var(B) = ∑ p (1 - p)`" in `thm:central-halo-size`, "`Var = ∑ w_i² p (1 - p)`" in
`thm:central-halo-weight`). -/
theorem variance_haloSum (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (c : Fin n → ℝ)
    {I X : Finset (Fin n)} (hI : Disjoint I X) :
    variance (haloSum c I X) (bernProd q)
      = ∑ v ∈ I, c v ^ 2 * (haloProb q X v * (1 - haloProb q X v)) := by
  have h : haloSum c I X = ∑ v ∈ I, fun ω : Ω n => c v * haloInd ω X v := by
    funext ω
    simp [haloSum, Finset.sum_apply]
  rw [h, IndepFun.variance_sum (fun v _ => memLp_config q _ 2)
    (fun v _ v' _ hne => (iIndepFun_smul_haloInd q c X).indepFun hne)]
  exact Finset.sum_congr rfl fun v hv =>
    variance_smul_haloInd hq (c v) (Finset.disjoint_left.1 hI hv)

/-- For coefficients in `[0, 1]` the variance of a weighted halo sum is at most its mean
("`Var(B) ≤ E[B]`" in the proof of `thm:central-halo-size`). -/
theorem variance_haloSum_le_integral (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) {c : Fin n → ℝ}
    (hc : ∀ v, c v ∈ Set.Icc (0 : ℝ) 1) {I X : Finset (Fin n)} (hI : Disjoint I X) :
    variance (haloSum c I X) (bernProd q) ≤ ∫ ω, haloSum c I X ω ∂(bernProd q) := by
  rw [variance_haloSum hq c hI, integral_haloSum hq c hI]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 := haloProb_nonneg hq X v
  have h1 := haloProb_le_one hq X v
  have hc0 := (hc v).1
  have hc1 := (hc v).2
  have : c v ^ 2 ≤ c v := by nlinarith
  have h3 : haloProb q X v * (1 - haloProb q X v) ≤ haloProb q X v := by nlinarith
  calc c v ^ 2 * (haloProb q X v * (1 - haloProb q X v))
      ≤ c v * haloProb q X v :=
        mul_le_mul this h3 (mul_nonneg h0 (by linarith)) hc0

/-- General bound: the variance of a weighted halo sum is at most `∑_{v ∈ I} c_v² p_v`. -/
theorem variance_haloSum_le (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (c : Fin n → ℝ)
    {I X : Finset (Fin n)} (hI : Disjoint I X) :
    variance (haloSum c I X) (bernProd q) ≤ ∑ v ∈ I, c v ^ 2 * haloProb q X v := by
  rw [variance_haloSum hq c hI]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [haloProb_nonneg hq X v, haloProb_le_one hq X v]

/-- `E|∂X| = ∑_{v ∉ X} P[v ∈ ∂X]` for arbitrary independent edge probabilities. -/
theorem integral_card_halo_gen (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (X : Finset (Fin n)) :
    ∫ ω, ((halo ω X).card : ℝ) ∂(bernProd q) = ∑ v ∈ Xᶜ, haloProb q X v := by
  simp_rw [card_halo_eq]
  rw [integral_haloSum hq _ disjoint_compl_left]
  simp

/-- `Var|∂X| = ∑_{v ∉ X} p_v (1 - p_v)` for arbitrary independent edge probabilities. -/
theorem variance_card_halo_gen (hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1) (X : Finset (Fin n)) :
    variance (fun ω : Ω n => ((halo ω X).card : ℝ)) (bernProd q)
      = ∑ v ∈ Xᶜ, haloProb q X v * (1 - haloProb q X v) := by
  have h : (fun ω : Ω n => ((halo ω X).card : ℝ)) = haloSum (fun _ => 1) Xᶜ X :=
    funext fun ω => card_halo_eq ω X
  rw [h, variance_haloSum hq _ disjoint_compl_left]
  simp

end Graph

/-! ## Part 3: the Chung-Lu model -/

section ChungLu

open HaloAssembly

variable {γ : ℝ} {n : ℕ}

/-- The weights are nonnegative, with no hypothesis on `γ` and `n`. -/
theorem wt_nonneg (γ : ℝ) (n : ℕ) (i : Fin n) : 0 ≤ wt γ n i :=
  Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) _

theorem Ssum_nonneg (γ : ℝ) (n : ℕ) : 0 ≤ Ssum γ n :=
  Finset.sum_nonneg fun i _ => wt_nonneg γ n i

/-- The Chung-Lu probabilities are symmetric. -/
theorem pr_comm (γ : ℝ) (n : ℕ) (u v : Fin n) : pr γ n u v = pr γ n v u := by
  unfold pr; rw [mul_comm]

/-- The Chung-Lu probabilities are nonnegative, with no hypothesis on `γ` and `n` (compare
`HaloAssembly.pr_nonneg`). -/
theorem pr_nonneg' (γ : ℝ) (n : ℕ) (u v : Fin n) : 0 ≤ pr γ n u v :=
  le_min (div_nonneg (mul_nonneg (wt_nonneg γ n u) (wt_nonneg γ n v)) (Ssum_nonneg γ n))
    zero_le_one

theorem pr_mem_Icc (γ : ℝ) (n : ℕ) (u v : Fin n) : pr γ n u v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pr_nonneg' γ n u v, pr_le_one u v⟩

/-- The Chung-Lu edge probability `p_e = min (w_u w_v / S, 1)` of the unordered pair
`e = {u, v}`: the lift of `HaloAssembly.pr` to `Sym2`. -/
noncomputable def pe (γ : ℝ) (n : ℕ) : Edge n → ℝ :=
  Sym2.lift ⟨pr γ n, pr_comm γ n⟩

@[simp] theorem pe_mk (γ : ℝ) (n : ℕ) (u v : Fin n) : pe γ n s(u, v) = pr γ n u v := rfl

theorem pe_mem_Icc (γ : ℝ) (n : ℕ) (e : Edge n) : pe γ n e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e using Sym2.ind with
  | _ u v => exact pr_mem_Icc γ n u v

theorem pe_nonneg (γ : ℝ) (n : ℕ) (e : Edge n) : 0 ≤ pe γ n e := (pe_mem_Icc γ n e).1

theorem pe_le_one (γ : ℝ) (n : ℕ) (e : Edge n) : pe γ n e ≤ 1 := (pe_mem_Icc γ n e).2

/-- The Chung-Lu measure on the configurations of `Fin n` (paper, Section "The model"): the
edges are independent, the edge `{u, v}` being present with probability `pr γ n u v`. It is an
abbreviation of `bernProd (pe γ n)`, so every lemma of Parts 1 and 2 applies verbatim, with
`pe_mem_Icc γ n` as the hypothesis `hq`. -/
noncomputable abbrev μ (γ : ℝ) (n : ℕ) : Measure (Ω n) := bernProd (pe γ n)

theorem haloProb_pe (γ : ℝ) (n : ℕ) (X : Finset (Fin n)) (v : Fin n) :
    haloProb (pe γ n) X v = 1 - ∏ u ∈ X, (1 - pr γ n u v) := rfl

/-- The edge `{u, v}` is present with probability `p_uv`. -/
theorem prob_adj_CL (γ : ℝ) (n : ℕ) (u v : Fin n) :
    (μ γ n).real {ω | adj ω u v} = pr γ n u v :=
  prob_adj (pe_mem_Icc γ n) u v

/-- A pair with `p_uv = 1` is an edge almost surely (the "guaranteed" vertices of
`lemma:whalo`, Case A). -/
theorem ae_adj_CL {u v : Fin n} (h : pr γ n u v = 1) : ∀ᵐ ω ∂(μ γ n), adj ω u v :=
  ae_adj_of_eq_one (q := pe γ n) h

/-- `lemma:whalo`, Step 2: "by the independence of the edges,
`P[v ∈ ∂X] = 1 - ∏_{u ∈ X} (1 - p_uv)`" for `v ∉ X`. -/
theorem prob_mem_halo_CL (γ : ℝ) {n : ℕ} {X : Finset (Fin n)} {v : Fin n} (hv : v ∉ X) :
    (μ γ n).real {ω | v ∈ halo ω X} = 1 - ∏ u ∈ X, (1 - pr γ n u v) :=
  prob_mem_halo (pe_mem_Icc γ n) hv

/-- `lemma:whalo`: `E|∂X| = φ(X)`, where `φ(X) = ∑_{v ∉ X} (1 - ∏_{u ∈ X} (1 - p_uv))` is
`HaloAssembly.phi`. -/
theorem integral_card_halo (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) :
    ∫ ω, ((halo ω X).card : ℝ) ∂(μ γ n) = phi γ n X :=
  integral_card_halo_gen (pe_mem_Icc γ n) X

/-- `lemma:whaloweight`: `E[W(∂X)] = H(X)`, where
`H(X) = ∑_{v ∉ X} w_v (1 - ∏_{u ∈ X} (1 - p_uv))` is `HaloAssembly.Hw`. -/
theorem integral_Wt_halo (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) :
    ∫ ω, Wt γ n (halo ω X) ∂(μ γ n) = Hw γ n X := by
  have h : (fun ω : Ω n => Wt γ n (halo ω X)) = haloSum (wt γ n) Xᶜ X :=
    funext fun ω => sum_halo_eq (wt γ n) ω X
  rw [h]
  exact integral_haloSum (pe_mem_Icc γ n) _ disjoint_compl_left

/-- `thm:central-halo-size`: `Var|∂X| = ∑_{v ∉ X} p_v (1 - p_v)`, with `p_v = P[v ∈ ∂X]`. -/
theorem variance_card_halo (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) :
    variance (fun ω : Ω n => ((halo ω X).card : ℝ)) (μ γ n)
      = ∑ v ∈ Xᶜ, (1 - ∏ u ∈ X, (1 - pr γ n u v)) * (1 - (1 - ∏ u ∈ X, (1 - pr γ n u v))) :=
  variance_card_halo_gen (pe_mem_Icc γ n) X

/-- `thm:central-halo-size`: `Var|∂X| ≤ E|∂X| = φ(X)`. -/
theorem variance_card_halo_le (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) :
    variance (fun ω : Ω n => ((halo ω X).card : ℝ)) (μ γ n) ≤ phi γ n X := by
  have h : (fun ω : Ω n => ((halo ω X).card : ℝ)) = haloSum (fun _ => 1) Xᶜ X :=
    funext fun ω => card_halo_eq ω X
  rw [← integral_card_halo, h]
  exact variance_haloSum_le_integral (pe_mem_Icc γ n) (fun _ => ⟨zero_le_one, le_rfl⟩)
    disjoint_compl_left

/-- `thm:central-halo-weight`: `Var W(∂X) = ∑_{v ∉ X} w_v² p_v (1 - p_v)`. -/
theorem variance_Wt_halo (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) :
    variance (fun ω : Ω n => Wt γ n (halo ω X)) (μ γ n)
      = ∑ v ∈ Xᶜ, wt γ n v ^ 2 *
          ((1 - ∏ u ∈ X, (1 - pr γ n u v)) * (1 - (1 - ∏ u ∈ X, (1 - pr γ n u v)))) := by
  have h : (fun ω : Ω n => Wt γ n (halo ω X)) = haloSum (wt γ n) Xᶜ X :=
    funext fun ω => sum_halo_eq (wt γ n) ω X
  rw [h]
  exact variance_haloSum (pe_mem_Icc γ n) _ disjoint_compl_left

/-- Mean of the restricted weighted halo sum `∑_{v ∈ I} c_v 1[v ∈ ∂X]`, `I` disjoint from `X`
(the paper's `B` is `I = {i | i > h_n}`, `c = 1`, `X = C̄_n`). -/
theorem integral_haloSum_CL (γ : ℝ) {n : ℕ} (c : Fin n → ℝ) {I X : Finset (Fin n)}
    (hI : Disjoint I X) :
    ∫ ω, haloSum c I X ω ∂(μ γ n) = ∑ v ∈ I, c v * (1 - ∏ u ∈ X, (1 - pr γ n u v)) :=
  integral_haloSum (pe_mem_Icc γ n) c hI

/-- Variance of the restricted weighted halo sum `∑_{v ∈ I} c_v 1[v ∈ ∂X]`, `I` disjoint from
`X`: "`Var(B) = ∑ p (1 - p)`" and "`Var = ∑ w_i² p (1 - p)`". -/
theorem variance_haloSum_CL (γ : ℝ) {n : ℕ} (c : Fin n → ℝ) {I X : Finset (Fin n)}
    (hI : Disjoint I X) :
    variance (haloSum c I X) (μ γ n)
      = ∑ v ∈ I, c v ^ 2 *
          ((1 - ∏ u ∈ X, (1 - pr γ n u v)) * (1 - (1 - ∏ u ∈ X, (1 - pr γ n u v)))) :=
  variance_haloSum (pe_mem_Icc γ n) c hI

/-- "`Var(B) ≤ E[B]`" for coefficients in `[0, 1]`. -/
theorem variance_haloSum_le_integral_CL (γ : ℝ) {n : ℕ} {c : Fin n → ℝ}
    (hc : ∀ v, c v ∈ Set.Icc (0 : ℝ) 1) {I X : Finset (Fin n)} (hI : Disjoint I X) :
    variance (haloSum c I X) (μ γ n) ≤ ∫ ω, haloSum c I X ω ∂(μ γ n) :=
  variance_haloSum_le_integral (pe_mem_Icc γ n) hc hI

/-- The variance of a weighted halo sum is at most `∑_{v ∈ I} c_v² p_v`. -/
theorem variance_haloSum_le_CL (γ : ℝ) {n : ℕ} (c : Fin n → ℝ) {I X : Finset (Fin n)}
    (hI : Disjoint I X) :
    variance (haloSum c I X) (μ γ n)
      ≤ ∑ v ∈ I, c v ^ 2 * (1 - ∏ u ∈ X, (1 - pr γ n u v)) :=
  variance_haloSum_le (pe_mem_Icc γ n) c hI

/-- The indicators `1[v ∈ ∂X]` are mutually independent in the Chung-Lu model. -/
theorem iIndepFun_haloInd_CL (γ : ℝ) {n : ℕ} (X : Finset (Fin n)) :
    iIndepFun (fun (v : Fin n) (ω : Ω n) => haloInd ω X v) (μ γ n) :=
  iIndepFun_haloInd (pe γ n) X

end ChungLu

/-!
## User guide for later modules

**The space.** `Ω n = Edge n → Bool` with `Edge n = Sym2 (Fin n)`; `μ γ n` is *reducibly*
`bernProd (pe γ n)`, a product of independent Bernoulli coordinates. Every lemma stated for
`bernProd q` applies to `μ γ n` verbatim; when a lemma asks for
`hq : ∀ e, q e ∈ Set.Icc (0 : ℝ) 1`, pass `pe_mem_Icc γ n`. No hypothesis on `γ` or `n` is ever
needed (`pr` is in `[0, 1]` unconditionally, see `pr_mem_Icc`; for `n = 0` the space is a point).
`pe γ n s(u, v) = pr γ n u v` holds by `rfl` / `simp` (`pe_mk`).

**Measurability and integrability never need an argument.** The space is finite and discrete:
use `measurableSet_config`, `measurable_config`, `integrable_config`, `memLp_config`, or directly
mathlib's `.of_discrete` / `.of_finite`. Expectations can be expanded as finite sums over
configurations with `integral_bernProd`.

**"Depends only on the edges in `A`".** For a random variable `f : Ω n → β` and a set of edges
`A : Set (Edge n)`, write mathlib's `DependsOn f A`
(`∀ x y, (∀ e ∈ A, x e = y e) → f x = f y`). For an event `E : Set (Ω n)` write
`DependsOn (fun ω => ω ∈ E) A`. Closure lemmas: `DependsOn.mono`, `DependsOn.comp'`,
`dependsOn_prodMk`, `dependsOn_coord`, `dependsOn_mem_preimage`, `dependsOn_mem_compl`,
`dependsOn_mem_inter`, `dependsOn_mem_union`, `dependsOn_mem_biInter`, `dependsOn_mem_cylinder`;
for the halo: `dependsOn_mem_halo` and `dependsOn_haloInd` (edges `cut X v`), `dependsOn_halo`
and `dependsOn_haloSum` (edges `boundaryEdges X`).

**Independence.** `indepFun_of_dependsOn` (two variables, disjoint edge sets),
`iIndepFun_of_dependsOn` (a family, pairwise disjoint edge sets), `indepSet_of_dependsOn`,
`measure_inter_of_dependsOn` and `measureReal_inter_of_dependsOn` (events:
`P[E ∩ F] = P[E] P[F]`), `iIndepFun_coord` (the edges themselves).

**Computing probabilities.** `bernProd_real_coord_true` / `prob_adj_CL` (one edge),
`bernProd_real_all_false`, `bernProd_real_all_true`, `bernProd_real_exists_true` (a finite set
of edges), `bernProd_real_cylinder` (prescribed values on a finite set of edges, in terms of
`bw`), `ae_adj_CL` (edges of probability one). Probabilities are stated with `Measure.real`;
the `ℝ≥0∞` forms are `bernProd_cylinder` and `measure_inter_of_dependsOn`.

**Conditioning on an exploration.** The design choice of a product space indexed by edges is
meant for exploration arguments: an exploration history is an event `E` that depends only on
the set `A` of explored edges (typically a cylinder, `dependsOn_mem_cylinder`), and then, when
`μ E ≠ 0`, under the conditional measure `(μ γ n)[|E]`:
* events and variables on unexplored edges keep their law (`cond_apply_of_dependsOn`,
  `map_cond_of_dependsOn`, `integral_cond_of_dependsOn`, `cond_real_coord_true`);
* families depending on pairwise disjoint sets of unexplored edges stay mutually independent
  (`iIndepFun_cond_of_dependsOn`, `iIndepFun_coord_cond`).
When the explored set is itself random, partition the space according to the history (finitely
many cylinders) and apply these lemmas on each piece.

**The halo.** `halo ω X` is the paper's `∂X`; `haloInd ω X v` is the real indicator of
`v ∈ ∂X` and `haloSum c I X ω = ∑ v ∈ I, c v * haloInd ω X v`. Rewrite `|∂X|` and `W(∂X)` as
halo sums with `card_halo_eq` and `sum_halo_eq`. Main results: `prob_mem_halo_CL`,
`integral_card_halo` (`E|∂X| = φ(X)`), `integral_Wt_halo` (`E[W(∂X)] = H(X)`),
`iIndepFun_haloInd_CL`, `variance_card_halo`, `variance_card_halo_le`, `variance_Wt_halo`, and,
for sums restricted to `I` disjoint from `X` with arbitrary coefficients,
`integral_haloSum_CL`, `variance_haloSum_CL`, `variance_haloSum_le_integral_CL`,
`variance_haloSum_le_CL`.
-/

end CLModel

end ChungLuShells
