/-
  Harmonic centrality in the whole graph equals harmonic centrality in
  the connected component (the giant), used in Theorem
  `thm:harmonic-centrality-expected`.

  The paper computes harmonic centrality in the whole random graph, while
  `ChungLuShells.AsymHarmonic.harmonic_centrality_expected` is stated for
  the giant component modelled as a connected graph on its own vertex
  type.  This file proves the bridge:

  * `harm_eq_sum_reachable`: `harm_G(v)` only sees the vertices reachable
    from `v` (unreachable vertices have `dist = 0` and `1/0 = 0`);
  * `dist_toSimpleGraph`: distances inside the component graph
    `c.toSimpleGraph = G.induce c.supp` agree with distances in `G`;
  * `harm_toSimpleGraph`: hence `harm` in the component graph equals
    `harm_G`; the component graph is connected
    (`SimpleGraph.ConnectedComponent.connected_toSimpleGraph`);
  * `harmonic_centrality_expected_whole`: Theorem
    `thm:harmonic-centrality-expected` restated for the whole graph.
-/
import Mathlib
import ChungLuShells.Harmonic
import ChungLuShells.AsymHarmonic

open Filter Finset MeasureTheory

namespace ChungLuShells

namespace HarmGiant

section Deterministic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The term `u = v` contributes `1/0 = 0`, so `harm_G(v)` is the sum of
`1/dist_G(v,u)` over all `u`. -/
theorem harm_eq_sum_univ (v : V) :
    harm G v = ∑ u, (1 : ℝ) / (G.dist v u) := by
  rw [harm, ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  simp

/-- Theorem `thm:harmonic-centrality-expected`, modelling step: harmonic
centrality only sees the connected component of `v`.  Unreachable
vertices have `dist = 0` and contribute `1/0 = 0`. -/
theorem harm_eq_sum_reachable [DecidableRel G.Reachable] (v : V) :
    harm G v = ∑ u ∈ (Finset.univ.filter fun u => G.Reachable v u).erase v,
      (1 : ℝ) / (G.dist v u) := by
  rw [harm, ← Finset.filter_erase, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · rfl
  · simp [SimpleGraph.dist_eq_zero_of_not_reachable h]

omit [Fintype V] [DecidableEq V] in
/-- A walk in `G` starting inside the component `c` lifts to a walk of the
same length in the component graph `c.toSimpleGraph`. -/
theorem exists_lift_walk (c : G.ConnectedComponent) {u w : V} (p : G.Walk u w)
    (hu : u ∈ c) (hw : w ∈ c) :
    ∃ q : c.toSimpleGraph.Walk ⟨u, hu⟩ ⟨w, hw⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b d h p ih =>
    have hb : b ∈ c := c.mem_supp_of_adj_mem_supp hu h
    obtain ⟨q, hq⟩ := ih hb hw
    have h' : c.toSimpleGraph.Adj ⟨a, hu⟩ ⟨b, hb⟩ := h
    exact ⟨SimpleGraph.Walk.cons h' q, by simp [hq]⟩

omit [Fintype V] [DecidableEq V] in
/-- Theorem `thm:harmonic-centrality-expected`, modelling step: distances
between vertices of a connected component are the same in the component
graph and in `G`. -/
theorem dist_toSimpleGraph (c : G.ConnectedComponent) (x y : c) :
    c.toSimpleGraph.dist x y = G.dist x y := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp hx hy).exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := exists_lift_walk G c p hx hy
    calc c.toSimpleGraph.dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ q.length := SimpleGraph.dist_le q
      _ = G.dist x y := by rw [hq, hp]
  · obtain ⟨q, hq⟩ := c.connected_toSimpleGraph.exists_walk_length_eq_dist x y
    calc G.dist x y ≤ (q.map c.toSimpleGraph_hom).length := SimpleGraph.dist_le _
      _ = c.toSimpleGraph.dist x y := by rw [SimpleGraph.Walk.length_map, hq]

variable [DecidableRel G.Adj]

/-- Membership in a connected component is decidable (via
`SimpleGraph.ConnectedComponent.instDecidableMemSupp`), so the vertex type
of a component is a `Fintype`. -/
instance instDecidableMemComponent (c : G.ConnectedComponent) : DecidablePred (· ∈ c) :=
  fun v => inferInstanceAs (Decidable (v ∈ c.supp))

/-- Theorem `thm:harmonic-centrality-expected`, modelling step: harmonic
centrality computed in the component graph `c.toSimpleGraph` (a connected
graph on the vertices of `c`) equals harmonic centrality in `G`. -/
theorem harm_toSimpleGraph (c : G.ConnectedComponent) (x : c) :
    harm c.toSimpleGraph x = harm G x := by
  rw [harm_eq_sum_univ, harm_eq_sum_univ,
    ← Fintype.sum_subtype_add_sum_subtype (fun u => u ∈ c)]
  have hzero : ∑ u : {u // ¬ u ∈ c}, (1 : ℝ) / (G.dist (x : V) u) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hnr : ¬ G.Reachable x u := fun h =>
      u.2 ((c.mem_supp_iff u).2
        ((SimpleGraph.ConnectedComponent.sound h).symm.trans ((c.mem_supp_iff x).1 x.2)))
    simp [SimpleGraph.dist_eq_zero_of_not_reachable hnr]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun u _ => by rw [dist_toSimpleGraph]

omit [DecidableRel G.Adj] in
/-- Theorem `thm:harmonic-centrality-expected`, modelling step: the shell
index `t(u) = d(u, C̄_n)` computed in the component graph equals the one
computed in `G` (with the clique viewed as a set of vertices of `G`). -/
theorem tIdx_toSimpleGraph (c : G.ConnectedComponent) [Fintype c] (C : Finset c) (x : c) :
    AsymHarmonic.tIdx c.toSimpleGraph C x
      = AsymHarmonic.tIdx G (C.map (Function.Embedding.subtype _)) x := by
  by_cases hC : C.Nonempty
  · have hC' : (C.map (Function.Embedding.subtype _)).Nonempty := hC.map
    rw [AsymHarmonic.tIdx_eq _ hC, AsymHarmonic.tIdx_eq _ hC']
    unfold shellIdx
    congr 1
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun y _ => dist_toSimpleGraph G c x y
  · have hC' : ¬ (C.map (Function.Embedding.subtype _)).Nonempty := by
      rwa [Finset.map_nonempty]
    simp [AsymHarmonic.tIdx, hC, hC']

end Deterministic

section Probabilistic

open AsymHarmonic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}

/-- Theorem `thm:harmonic-centrality-expected` for the whole graph.

`H n ω` is the whole random graph on the vertex type `W n ω`, `giant n ω`
a connected component of it (the giant `G_n`), and `C n ω` the certified
clique as a set of vertices of the giant.  The hypotheses are those of
`AsymHarmonic.harmonic_centrality_expected` for the component graph
`(giant n ω).toSimpleGraph` (which is connected, so no connectivity
hypothesis is needed).  The conclusion is about harmonic centrality
`harm (H n ω) v` in the whole graph, for every vertex `v` of the giant
whose shell index in the whole graph is `s`: the modelling step
"harmonic centrality in the whole graph equals harmonic centrality in the
giant" is discharged by `harm_toSimpleGraph` and `tIdx_toSimpleGraph`. -/
theorem harmonic_centrality_expected_whole {γ ζ c : ℝ} (h2 : 2 < γ) (h3 : γ < 3)
    (hζ : 0 < ζ) (hc : 0 < c)
    (W : ℕ → Ω → Type*) [∀ n ω, Fintype (W n ω)] [∀ n ω, DecidableEq (W n ω)]
    (H : ∀ n ω, SimpleGraph (W n ω)) [∀ n ω, DecidableRel (H n ω).Adj]
    (giant : ∀ n ω, (H n ω).ConnectedComponent) (C : ∀ n ω, Finset (giant n ω))
    (hclique : WHP μ (fun n => {ω | (C n ω).Nonempty ∧
      (giant n ω).toSimpleGraph.IsClique (C n ω : Set (giant n ω))}))
    (hgiant : ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      |(Fintype.card (giant n ω) : ℝ) - ζ * n| ≤ η * (ζ * n)}))
    (hinner : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → WHP μ (fun n => {ω |
      (((univ : Finset (giant n ω)).filter
          (fun u => (tIdx (giant n ω).toSimpleGraph (C n ω) u : ℝ)
            ≤ (1 - ξ) * sMax γ n)).card : ℝ)
        ≤ n * Real.exp (-(c * Real.log n ^ ξ))}))
    (hfar : ∀ ξ : ℝ, 0 < ξ → ∀ η : ℝ, 0 < η → WHP μ (fun n => {ω |
      (((univ : Finset (giant n ω)).filter
          (fun u => (1 + ξ) * sMax γ n
            < tIdx (giant n ω).toSimpleGraph (C n ω) u)).card : ℝ) ≤ η * n}))
    (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    WHP μ (fun n => {ω | ∀ v : W n ω, v ∈ giant n ω →
      tIdx (H n ω) ((C n ω).map (Function.Embedding.subtype _)) v = s →
      (1 - ε) * (ζ * n / sMax γ n) ≤ harm (H n ω) v ∧
      harm (H n ω) v ≤ (1 + ε) * (ζ * n / sMax γ n)}) := by
  have h := harmonic_centrality_expected (μ := μ) h2 h3 hζ hc (fun n ω => giant n ω)
    (fun n ω => (giant n ω).toSimpleGraph) C
    (fun n ω => (giant n ω).connected_toSimpleGraph) hclique hgiant hinner hfar s hε
  refine h.mono (Eventually.of_forall fun n ω hω v hv hs => ?_)
  have hx := hω ⟨v, hv⟩ (by rw [tIdx_toSimpleGraph]; exact hs)
  rwa [harm_toSimpleGraph] at hx

end Probabilistic

end HarmGiant

end ChungLuShells
