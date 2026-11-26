/-
  Theorem `thm:harmonic-centrality`: the deterministic lower bound on
  harmonic centrality from the shell structure.

  Setting: a finite connected graph `G` (the paper works inside the
  giant component) and a nonempty clique `C`.  The shell index of a
  vertex `u` is its distance to `C` (`0` on `C` itself); the paper's
  shell `V(i)` is the fiber of index `i`.  For `v` of shell index `k`:

      harm(v) ≥ (∑_u 1/(k + idx(u) + 1)) - 1/(2k+1)
              = (∑_i |V(i)|/(k+i+1)) - 1/(2k+1),

  which is the paper's bound (the subtracted term accounting for `v`
  itself).  The key geometric fact is `d(v,u) ≤ k + idx(u) + 1`, via
  the hierarchical path: descend from `v` to its closest clique vertex,
  cross the clique (at most one edge), ascend to `u`.
-/
import Mathlib

open Finset

namespace ChungLuShells

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (C : Finset V)

/-- The shell index of `u`: its distance to the (nonempty) seed set `C`. -/
noncomputable def shellIdx (hC : C.Nonempty) (u : V) : ℕ :=
  (C.image fun c => G.dist u c).min' (hC.image _)

/-- Some clique vertex realizes the shell index. -/
theorem exists_shellIdx_witness (hC : C.Nonempty) (u : V) :
    ∃ c ∈ C, G.dist u c = shellIdx G C hC u := by
  have h := (C.image fun c => G.dist u c).min'_mem (hC.image _)
  simp only [Finset.mem_image] at h
  obtain ⟨c, hc, hdist⟩ := h
  exact ⟨c, hc, hdist⟩

/-- The shell index is a lower bound for the distance to any clique
vertex. -/
theorem shellIdx_le (hC : C.Nonempty) (u : V) {c : V} (hc : c ∈ C) :
    shellIdx G C hC u ≤ G.dist u c :=
  (C.image fun c => G.dist u c).min'_le _ (Finset.mem_image_of_mem _ hc)

/-- The hierarchical-path bound (core of Theorem `thm:harmonic-centrality`):
in a connected graph, if `C` is a nonempty clique then
`d(v,u) ≤ idx(v) + idx(u) + 1` for all vertices `v, u`. -/
theorem dist_le_hierarchical (hconn : G.Connected) (hclique : G.IsClique C)
    (hC : C.Nonempty) (v u : V) :
    G.dist v u ≤ shellIdx G C hC v + shellIdx G C hC u + 1 := by
  obtain ⟨cv, hcv, hdv⟩ := exists_shellIdx_witness G C hC v
  obtain ⟨cu, hcu, hdu⟩ := exists_shellIdx_witness G C hC u
  have hcc : G.dist cv cu ≤ 1 := by
    by_cases h : cv = cu
    · simp [h]
    · have hadj : G.Adj cv cu := hclique hcv hcu h
      calc G.dist cv cu ≤ hadj.toWalk.length := SimpleGraph.dist_le _
        _ = 1 := rfl
  calc G.dist v u ≤ G.dist v cv + G.dist cv u := hconn.dist_triangle
    _ ≤ G.dist v cv + (G.dist cv cu + G.dist cu u) := by
        have := hconn.dist_triangle (u := cv) (v := cu) (w := u)
        omega
    _ ≤ shellIdx G C hC v + (1 + shellIdx G C hC u) := by
        rw [hdv]
        have h1 : G.dist cu u = G.dist u cu := SimpleGraph.dist_comm ..
        omega
    _ = shellIdx G C hC v + shellIdx G C hC u + 1 := by omega

/-- The shell index is `1`-Lipschitz along graph distances
(inequality `eqn:shell-lipschitz`, used in the proof of Theorem
`thm:harmonic-centrality-expected`): `idx(u) ≤ d(u,v) + idx(v)`.
Together with its symmetric form (swap `u` and `v` and use
`SimpleGraph.dist_comm`) it gives `d(v,u) ≥ |idx(u) - idx(v)|`. -/
theorem shellIdx_le_dist_add (hconn : G.Connected) (hC : C.Nonempty)
    (u v : V) :
    shellIdx G C hC u ≤ G.dist u v + shellIdx G C hC v := by
  obtain ⟨c, hc, hdc⟩ := exists_shellIdx_witness G C hC v
  calc shellIdx G C hC u ≤ G.dist u c := shellIdx_le G C hC u hc
    _ ≤ G.dist u v + G.dist v c := hconn.dist_triangle
    _ = G.dist u v + shellIdx G C hC v := by rw [hdc]

/-- Harmonic centrality of `v` (sum over the other vertices of the
reciprocal distances; in a connected graph all terms are finite). -/
noncomputable def harm (v : V) : ℝ :=
  ∑ u ∈ Finset.univ.erase v, (1 : ℝ) / (G.dist v u)

/-- Theorem `thm:harmonic-centrality`, vertex-sum form: for `v` of shell
index `k`,
`harm(v) ≥ (∑_u 1/(k + idx(u) + 1)) - 1/(2k+1)`. -/
theorem harm_lower_bound (hconn : G.Connected) (hclique : G.IsClique C)
    (hC : C.Nonempty) (v : V) :
    (∑ u, (1 : ℝ) / (shellIdx G C hC v + shellIdx G C hC u + 1))
        - 1 / (2 * shellIdx G C hC v + 1)
      ≤ harm G v := by
  classical
  set k := shellIdx G C hC v with hk
  -- the `v` term of the full sum is `1/(2k+1)`
  have hv_term : (1 : ℝ) / (k + k + 1) = 1 / (2 * k + 1) := by norm_num; ring_nf
  have hsplit : (∑ u, (1 : ℝ) / (k + shellIdx G C hC u + 1))
      = (∑ u ∈ Finset.univ.erase v, (1 : ℝ) / (k + shellIdx G C hC u + 1))
        + 1 / (2 * k + 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← hk, hv_term]
  rw [hsplit, add_sub_cancel_right]
  -- now compare term by term on `univ.erase v`
  apply Finset.sum_le_sum
  intro u hu
  have hne : u ≠ v := Finset.ne_of_mem_erase hu
  have hdist_pos : 0 < G.dist v u :=
    hconn.pos_dist_of_ne (Ne.symm hne)
  have hdist_le : G.dist v u ≤ k + shellIdx G C hC u + 1 :=
    dist_le_hierarchical G C hconn hclique hC v u
  have h1 : (0:ℝ) < G.dist v u := by exact_mod_cast hdist_pos
  apply one_div_le_one_div_of_le h1
  exact_mod_cast hdist_le

/-- Theorem `thm:harmonic-centrality`, shell-sum form: writing `V(i)` for
the `i`-th shell (the fiber of `shellIdx` at `i`) and summing over the
occupied shell indices,
`harm(v) ≥ (∑_i |V(i)|/(k+i+1)) - 1/(2k+1)`. -/
theorem harm_lower_bound_shells (hconn : G.Connected) (hclique : G.IsClique C)
    (hC : C.Nonempty) (v : V) :
    (∑ i ∈ Finset.univ.image (shellIdx G C hC),
        ((Finset.univ.filter (fun u => shellIdx G C hC u = i)).card : ℝ)
          / (shellIdx G C hC v + i + 1))
        - 1 / (2 * shellIdx G C hC v + 1)
      ≤ harm G v := by
  classical
  have hfiber : (∑ u, (1 : ℝ) / (shellIdx G C hC v + shellIdx G C hC u + 1))
      = ∑ i ∈ Finset.univ.image (shellIdx G C hC),
          ((Finset.univ.filter (fun u => shellIdx G C hC u = i)).card : ℝ)
            / (shellIdx G C hC v + i + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun u _ => Finset.mem_image_of_mem (shellIdx G C hC) (Finset.mem_univ u))
      (fun u => (1 : ℝ) / (shellIdx G C hC v + shellIdx G C hC u + 1))]
    apply Finset.sum_congr rfl
    intro i _
    calc ∑ u ∈ Finset.univ.filter (fun u => shellIdx G C hC u = i),
          (1 : ℝ) / (shellIdx G C hC v + shellIdx G C hC u + 1)
        = ∑ _u ∈ Finset.univ.filter (fun u => shellIdx G C hC u = i),
            (1 : ℝ) / (shellIdx G C hC v + i + 1) :=
          Finset.sum_congr rfl fun u hu => by
            rw [(Finset.mem_filter.mp hu).2]
      _ = ((Finset.univ.filter (fun u => shellIdx G C hC u = i)).card : ℝ)
            / (shellIdx G C hC v + i + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [← hfiber]
  exact harm_lower_bound G C hconn hclique hC v

end ChungLuShells
