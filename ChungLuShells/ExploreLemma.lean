/-
Copyright (c) 2026. Released under the Apache 2.0 license (see LICENSE).

# The exploration step (Lemma `lemma:explore`)

This file states and proves Lemma `lemma:explore` of the paper on the concrete Chung-Lu
probability space of `CLModel.lean`, with the breadth-first exploration of `Exploration.lean`.

Let `X₀` be a fixed set of vertices, `L_0 = X₀`, `B_r = L_0 ∪ … ∪ L_r`, and let `L_{r+1}` be the
set of the vertices outside `B_r` adjacent to some vertex of `L_r` (`Exploration.shell`,
`Exploration.ball`, `Exploration.mem_shell_succ`). Conditionally on `L_0, …, L_r` (that is, under
the measure conditioned on the history event `Exploration.histEvent ω₀ X₀ k` of a reference
configuration `ω₀`, an atom of the exploration filtration of positive probability), the vertices
`u ∉ B_r` belong to `L_{r+1}` independently of each other, each with probability
`1 - ∏_{x ∈ L_r} (1 - p_ux)`.

* `mem_shell_succ_iff_mem_halo`: on the history event, a vertex outside `B_k` is in `L_{k+1}` if
  and only if it is in the halo of the (fixed) layer `L_k` of the reference configuration.
* `cond_real_mem_shell_succ`: the conditional probabilities.
* `iIndepFun_cond_mem_shell_succ`, `iIndepSet_cond_mem_shell_succ`: the conditional independence,
  for the Boolean indicators and for the events.
* `cond_real_forall_mem_shell_succ`: the joint form, the conditional probability that all the
  vertices of a set `S` disjoint from `B_k` are in `L_{k+1}` is the product of the single
  probabilities.

The nonemptiness of the seed assumed in the paper is not needed.
-/
import Mathlib
import ChungLuShells.CLModel
import ChungLuShells.Exploration

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ChungLuShells

namespace ExploreLemma

open CLModel HaloAssembly Exploration

variable {n : ℕ}

/-- Lemma `lemma:explore`, deterministic part: on the history event of `ω₀`, a vertex `u`
outside `B_k` belongs to `L_{k+1}` if and only if it belongs to the halo of the layer `L_k` of
`ω₀`, that is, if and only if it is adjacent to some vertex of `L_k`. -/
theorem mem_shell_succ_iff_mem_halo {ω ω₀ : Ω n} {X₀ : Finset (Fin n)} {k : ℕ}
    (h : ω ∈ histEvent ω₀ X₀ k) {u : Fin n} (hu : u ∉ ball ω₀ X₀ k) :
    u ∈ shell ω X₀ (k + 1) ↔ u ∈ halo ω (shell ω₀ X₀ k) := by
  rw [mem_shell_succ, ball_eq_of_mem h, h k le_rfl, mem_halo]
  have hus : u ∉ shell ω₀ X₀ k := fun h' => hu (shell_subset_ball ω₀ X₀ k h')
  simp only [hu, hus, not_false_eq_true, true_and]

/-- Under the conditional measure given the history event, an event has the same probability
as any event that coincides with it on the history event. -/
theorem cond_real_congr_on (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ) {S T : Set (Ω n)}
    (h : ∀ ω ∈ histEvent ω₀ X₀ k, ω ∈ S ↔ ω ∈ T) :
    ((μ γ n)[|histEvent ω₀ X₀ k]).real S = ((μ γ n)[|histEvent ω₀ X₀ k]).real T := by
  have hEm : MeasurableSet (histEvent ω₀ X₀ k) := measurableSet_config _
  have h1 : ∀ U : Set (Ω n), ((μ γ n)[|histEvent ω₀ X₀ k]).real U
      = ((μ γ n)[|histEvent ω₀ X₀ k]).real (histEvent ω₀ X₀ k ∩ U) := by
    intro U
    simp only [Measure.real, cond_inter_self hEm]
  rw [h1 S, h1 T]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff]
  exact and_congr_right fun hω => h ω hω

/-- Lemma `lemma:explore`, the probabilities: conditionally on the layers `L_0, …, L_k` (those
of the reference configuration `ω₀`), a vertex `u ∉ B_k` belongs to `L_{k+1}` with probability
`1 - ∏_{x ∈ L_k} (1 - p_ux)`. -/
theorem cond_real_mem_shell_succ (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) {u : Fin n} (hu : u ∉ ball ω₀ X₀ k) :
    ((μ γ n)[|histEvent ω₀ X₀ k]).real {ω | u ∈ shell ω X₀ (k + 1)}
      = 1 - ∏ x ∈ shell ω₀ X₀ k, (1 - pr γ n x u) := by
  rw [cond_real_congr_on γ ω₀ X₀ k (S := {ω | u ∈ shell ω X₀ (k + 1)})
    (T := {ω | u ∈ halo ω (shell ω₀ X₀ k)})
    fun ω hω => mem_shell_succ_iff_mem_halo hω hu]
  rw [Measure.real, cond_apply_of_dependsOn (pe γ n) (dependsOn_histEvent ω₀ X₀ k)
    (F := {ω | u ∈ halo ω (shell ω₀ X₀ k)}) (dependsOn_mem_halo (shell ω₀ X₀ k) u)
    (disjoint_touch_cut hu) hE0]
  exact prob_mem_halo_CL γ fun h => hu (shell_subset_ball ω₀ X₀ k h)

/-- Lemma `lemma:explore`, the independence: conditionally on the layers `L_0, …, L_k` (those
of the reference configuration `ω₀`), the vertices `u ∉ B_k` belong to `L_{k+1}` independently
of each other (Boolean indicators of the events `u ∈ L_{k+1}`). -/
theorem iIndepFun_cond_mem_shell_succ (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) :
    iIndepFun (fun (u : {u // u ∉ ball ω₀ X₀ k}) (ω : Ω n) =>
        decide ((u : Fin n) ∈ shell ω X₀ (k + 1))) ((μ γ n)[|histEvent ω₀ X₀ k]) := by
  have hhalo : iIndepFun (fun (u : {u // u ∉ ball ω₀ X₀ k}) (ω : Ω n) =>
      decide ((u : Fin n) ∈ halo ω (shell ω₀ X₀ k))) ((μ γ n)[|histEvent ω₀ X₀ k]) :=
    iIndepFun_cond_of_dependsOn (pe γ n) (dependsOn_histEvent ω₀ X₀ k)
      (B := fun u => cut (shell ω₀ X₀ k) u)
      (fun u _ _ h => decide_eq_decide.2 (dependsOn_mem_halo (shell ω₀ X₀ k) (u : Fin n) h).to_iff)
      (fun _ _ hne => disjoint_cut _ (fun h => hne (Subtype.ext h)))
      (fun u => disjoint_touch_cut u.2) hE0
  refine hhalo.congr fun u => ?_
  filter_upwards [ae_cond_mem (measurableSet_config (histEvent ω₀ X₀ k))] with ω hω
  exact decide_eq_decide.2 (mem_shell_succ_iff_mem_halo hω u.2).symm

/-- Lemma `lemma:explore`, the independence, in the form of events: conditionally on the layers
`L_0, …, L_k`, the events `u ∈ L_{k+1}`, for `u ∉ B_k`, are independent. -/
theorem iIndepSet_cond_mem_shell_succ (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) :
    iIndepSet (fun (u : {u // u ∉ ball ω₀ X₀ k}) => {ω : Ω n | (u : Fin n) ∈ shell ω X₀ (k + 1)})
      ((μ γ n)[|histEvent ω₀ X₀ k]) := by
  rw [iIndepSet_iff_meas_biInter fun _ => measurableSet_config _]
  intro S
  have h := (iIndepFun_cond_mem_shell_succ γ ω₀ X₀ k hE0).measure_inter_preimage_eq_mul S
    (sets := fun _ => {true}) (fun _ _ => MeasurableSet.of_discrete)
  have hset : ∀ u : {u // u ∉ ball ω₀ X₀ k},
      (fun ω : Ω n => decide ((u : Fin n) ∈ shell ω X₀ (k + 1))) ⁻¹' {true}
        = {ω : Ω n | (u : Fin n) ∈ shell ω X₀ (k + 1)} := by
    intro u
    ext ω
    simp
  simpa only [hset] using h

/-- Lemma `lemma:explore`, joint form: conditionally on the layers `L_0, …, L_k`, the
probability that all the vertices of a set `S` disjoint from `B_k` belong to `L_{k+1}` is the
product of the probabilities `1 - ∏_{x ∈ L_k} (1 - p_ux)`, `u ∈ S`. -/
theorem cond_real_forall_mem_shell_succ (γ : ℝ) (ω₀ : Ω n) (X₀ : Finset (Fin n)) (k : ℕ)
    (hE0 : μ γ n (histEvent ω₀ X₀ k) ≠ 0) (S : Finset {u // u ∉ ball ω₀ X₀ k}) :
    ((μ γ n)[|histEvent ω₀ X₀ k]).real {ω | ∀ u ∈ S, (u : Fin n) ∈ shell ω X₀ (k + 1)}
      = ∏ u ∈ S, (1 - ∏ x ∈ shell ω₀ X₀ k, (1 - pr γ n x u)) := by
  have h := (iIndepSet_iff_meas_biInter fun _ => measurableSet_config _).1
    (iIndepSet_cond_mem_shell_succ γ ω₀ X₀ k hE0) S
  have hset : {ω : Ω n | ∀ u ∈ S, (u : Fin n) ∈ shell ω X₀ (k + 1)}
      = ⋂ u ∈ S, {ω : Ω n | (u : Fin n) ∈ shell ω X₀ (k + 1)} := by
    ext ω
    simp
  rw [hset, Measure.real, h, ENNReal.toReal_prod]
  exact prod_congr rfl fun u _ => cond_real_mem_shell_succ γ ω₀ X₀ k hE0 u.2

end ExploreLemma

end ChungLuShells
