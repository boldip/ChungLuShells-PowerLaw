/-
  Lemma `lemma:intGamma`:
      ∫_0^∞ t^(1-γ) (1 - e^(-t)) dt = Γ(3-γ)/(γ-2)   for γ ∈ (2,3).

  The proof follows the paper: integration by parts on (0,∞) with
  `u = t^(2-γ)/(2-γ)` and `v = 1 - e^(-t)`; the boundary terms vanish
  (at 0 because `t^(2-γ)(1-e^(-t)) ≈ t^(3-γ) → 0`, needing γ < 3;
  at ∞ because `2-γ < 0`, needing γ > 2), and the remaining integral
  is the Euler integral for Γ(3-γ).  Both endpoint conditions of the
  paper appear exactly where expected, as does the integrability of
  the original integrand (t^(2-γ) near 0, t^(1-γ) near ∞).
-/
import Mathlib

open Real MeasureTheory Set Filter Topology

namespace ChungLuShells

/-- Lemma `lemma:intGamma` of the paper. -/
theorem integral_rpow_one_sub_exp {γ : ℝ} (h2 : 2 < γ) (h3 : γ < 3) :
    ∫ t in Ioi (0:ℝ), t ^ (1 - γ) * (1 - exp (-t))
      = Real.Gamma (3 - γ) / (γ - 2) := by
  have hne : (2:ℝ) - γ ≠ 0 := by intro h; nlinarith [sub_eq_zero.mp h]
  have h3γ : (0:ℝ) < 3 - γ := by linarith
  set u : ℝ → ℝ := fun t => t ^ (2 - γ) / (2 - γ) with hu_def
  set u' : ℝ → ℝ := fun t => t ^ (1 - γ) with hu'_def
  set v : ℝ → ℝ := fun t => 1 - exp (-t) with hv_def
  set v' : ℝ → ℝ := fun t => exp (-t) with hv'_def
  -- derivatives on (0,∞)
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt u (u' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h := (Real.hasDerivAt_rpow_const (p := 2 - γ) (Or.inl hx0)).div_const (2 - γ)
    have he : (2 - γ) * x ^ (2 - γ - 1) / (2 - γ) = x ^ (1 - γ) := by
      rw [mul_comm, mul_div_assoc, div_self hne, mul_one]
      congr 1
      ring
    rw [he] at h
    exact h
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x h1
    have h3 : HasDerivAt v (0 - exp (-x) * (-1)) x :=
      (hasDerivAt_const x (1:ℝ)).sub h2
    have : (0:ℝ) - exp (-x) * (-1) = exp (-x) := by ring
    rwa [this] at h3
  -- integrability of u·v' (the Euler Γ integrand, divided by 2-γ)
  have hGa : IntegrableOn (fun x : ℝ => exp (-x) * x ^ (2 - γ)) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent h3γ
    have he : (3 - γ) - 1 = 2 - γ := by ring
    simpa [he] using h
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    have h := hGa.div_const (2 - γ)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, hu_def, hv'_def]
    ring
  -- integrability of u'·v (the integrand of the lemma itself)
  have hmeas : ∀ s : Set ℝ, MeasurableSet s → (0:ℝ) ∉ s →
      AEStronglyMeasurable (u' * v) (volume.restrict s) := by
    intro s hs h0
    apply ContinuousOn.aestronglyMeasurable _ hs
    intro x hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    apply ContinuousWithinAt.mul
    · exact (Real.continuousAt_rpow_const x _ (Or.inl hx0)).continuousWithinAt
    · exact ((continuous_const.sub
        (Real.continuous_exp.comp continuous_neg)).continuousAt).continuousWithinAt
  have hv_mem : ∀ x : ℝ, 0 ≤ x → 0 ≤ v x ∧ v x ≤ 1 ∧ v x ≤ x := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · simp only [hv_def, sub_nonneg]
      exact exp_le_one_iff.mpr (by linarith)
    · simp only [hv_def]
      have : 0 < exp (-x) := exp_pos _
      linarith
    · simp only [hv_def]
      have := Real.add_one_le_exp (-x)
      linarith
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    have hsplit : (Ioc (0:ℝ) 1) ∪ (Ioi 1) = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hsplit]
    apply IntegrableOn.union
    · -- near 0: |u'·v| ≤ t^(2-γ), integrable since 2-γ > -1
      have hint : IntegrableOn (fun t : ℝ => t ^ (2 - γ)) (Ioc 0 1) := by
        have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by linarith : (-1:ℝ) < 2 - γ)
        rwa [intervalIntegrable_iff, uIoc_of_le zero_le_one] at h
      apply Integrable.mono hint
        (hmeas _ measurableSet_Ioc (by simp))
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      apply ae_of_all
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      obtain ⟨hv0, _, hvx⟩ := hv_mem x hx0.le
      have hu'pos : 0 ≤ u' x := Real.rpow_nonneg hx0.le _
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg hu'pos hv0),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc u' x * v x ≤ u' x * x := mul_le_mul_of_nonneg_left hvx hu'pos
        _ = x ^ (2 - γ) := by
            simp only [hu'_def]
            rw [← Real.rpow_add_one (ne_of_gt hx0)]
            congr 1
            ring
    · -- near ∞: |u'·v| ≤ t^(1-γ), integrable since 1-γ < -1
      have hint : IntegrableOn (fun t : ℝ => t ^ (1 - γ)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      apply Integrable.mono hint (hmeas _ measurableSet_Ioi (by simp))
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply ae_of_all
      intro x hx
      have hx0 : (0:ℝ) < x := lt_trans one_pos hx
      obtain ⟨hv0, hv1, _⟩ := hv_mem x hx0.le
      have hu'pos : 0 ≤ u' x := Real.rpow_nonneg hx0.le _
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg hu'pos hv0),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc u' x * v x ≤ u' x * 1 := mul_le_mul_of_nonneg_left hv1 hu'pos
        _ = x ^ (1 - γ) := by rw [mul_one]
  -- boundary term at 0⁺: |u·v| ≤ t^(3-γ)/(γ-2) → 0
  have h_zero : Tendsto (u * v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hbound : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖(u * v) x‖ ≤ x ^ (3 - γ) / (γ - 2) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : (0:ℝ) < x := hx
      obtain ⟨hv0, _, hvx⟩ := hv_mem x hx0.le
      have hupos : 0 ≤ x ^ (2 - γ) := Real.rpow_nonneg hx0.le _
      simp only [Pi.mul_apply]
      have habs : ‖u x * v x‖ = x ^ (2 - γ) * v x / (γ - 2) := by
        simp only [hu_def]
        rw [norm_mul, norm_div, Real.norm_of_nonneg hupos,
          Real.norm_of_nonneg hv0, Real.norm_of_nonpos (by linarith : 2 - γ ≤ 0)]
        rw [div_mul_eq_mul_div]
        congr 1
        linarith
      rw [habs, div_le_div_iff_of_pos_right (by linarith : (0:ℝ) < γ - 2)]
      calc x ^ (2 - γ) * v x ≤ x ^ (2 - γ) * x :=
            mul_le_mul_of_nonneg_left hvx hupos
        _ = x ^ (3 - γ) := by
            rw [← Real.rpow_add_one (ne_of_gt hx0)]
            congr 1
            ring
    have hg : Tendsto (fun t : ℝ => t ^ (3 - γ) / (γ - 2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (3 - γ)
        (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (ne_of_gt h3γ)] at h
      have h' : Tendsto (fun t : ℝ => t ^ (3 - γ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        h.mono_left nhdsWithin_le_nhds
      have := h'.div_const (γ - 2)
      simpa using this
    exact squeeze_zero_norm' hbound hg
  -- boundary term at ∞: t^(2-γ) → 0 and v bounded
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (2 - γ)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < γ - 2)
      have he : ∀ t : ℝ, t ^ (-(γ - 2)) = t ^ (2 - γ) := by
        intro t; congr 1; ring
      simpa [he] using h
    have h2 : Tendsto v atTop (𝓝 1) := by
      have := tendsto_exp_neg_atTop_nhds_zero
      simpa [hv_def] using tendsto_const_nhds.sub this
    have h12 := (h1.div_const (2 - γ)).mul h2
    have he : (fun t : ℝ => t ^ (2 - γ) / (2 - γ) * v t) = u * v := by
      funext t
      simp [hu_def]
    rw [he] at h12
    simpa using h12
  -- integration by parts
  have key := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    hu hv huv' hu'v h_zero h_infty
  -- key : ∫ u·v' = 0 - 0 - ∫ u'·v
  have hL : ∫ x in Ioi (0:ℝ), u x * v' x = Real.Gamma (3 - γ) / (2 - γ) := by
    rw [Real.Gamma_eq_integral h3γ, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    show u x * v' x = exp (-x) * x ^ (3 - γ - 1) / (2 - γ)
    simp only [hu_def, hv'_def]
    rw [show (3:ℝ) - γ - 1 = 2 - γ by ring]
    ring
  have hfinal : ∫ x in Ioi (0:ℝ), u' x * v x
      = -(Real.Gamma (3 - γ) / (2 - γ)) := by
    rw [hL] at key
    linarith
  calc ∫ t in Ioi (0:ℝ), t ^ (1 - γ) * (1 - exp (-t))
      = ∫ x in Ioi (0:ℝ), u' x * v x := rfl
    _ = -(Real.Gamma (3 - γ) / (2 - γ)) := hfinal
    _ = Real.Gamma (3 - γ) / (γ - 2) := by
        rw [show γ - 2 = -(2 - γ) by ring, div_neg]

end ChungLuShells
