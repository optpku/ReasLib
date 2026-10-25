/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Calculus.IntervalExtension
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Pseudo.Real

@[expose] public section

/-- A uniform bound on derivative error on a closed interval bounds its integral error by the interval length times that bound. -/
private lemma UniformLimitsDeriv.integral_error_bound
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (g gExt : ℝ → ℝ) {n : ℕ}
    {x0 x δ : ℝ}
    (h_gExt_eq : ∀ t ∈ Set.Icc a b, gExt t = g t)
    (h_bound : ∀ t ∈ Set.Icc a b, ‖deriv (f n) t - g t‖ ≤ δ)
    (hδ_nonneg : 0 ≤ δ)
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ ≤ δ * (b - a) := by
  have huIcc_subset : Set.uIcc x0 x ⊆ Set.Icc a b :=
    (Set.ordConnected_Icc).uIcc_subset hx0 hx
  have hnorm_uIoc : ∀ t ∈ Set.uIoc x0 x, ‖deriv (f n) t - gExt t‖ ≤ δ := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := huIcc_subset (Set.uIoc_subset_uIcc ht)
    calc
      ‖deriv (f n) t - gExt t‖ = ‖deriv (f n) t - g t‖ := by rw [h_gExt_eq t htIcc]
      _ ≤ δ := h_bound t htIcc
  have h_int : ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ ≤ δ * |x - x0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm_uIoc
  have h_len : |x - x0| ≤ b - a :=
    by simpa only [Real.dist_eq] using Real.dist_le_of_mem_Icc hx hx0
  have h_mul : δ * |x - x0| ≤ δ * (b - a) :=
    mul_le_mul_of_nonneg_left h_len hδ_nonneg
  exact h_int.trans h_mul

/-- The distance to a function reconstructed by an integral is bounded by the basepoint error plus the integrated derivative error. -/
private lemma UniformLimitsDeriv.dist_le_base_error_add_integral_error
    {a b : ℝ} (f : ℕ → ℝ → ℝ) (gExt : ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    {n : ℕ} (hn : 1 ≤ n) {x0 x l : ℝ}
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (h_int_gExt : IntervalIntegrable gExt MeasureTheory.volume x0 x) :
    dist (f n x) (l + ∫ t in x0..x, gExt t) ≤
      dist (f n x0) l + ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ := by
  have hsub : f n x - f n x0 = ∫ t in x0..x, deriv (f n) t :=
    (intervalIntegral.integral_deriv_eq_sub_of_differentiableOn_Icc
      (f n) (h_diff n hn) (h_diff_cont n hn) hx0 hx).symm
  have huIcc_subset : Set.uIcc x0 x ⊆ Set.Icc a b :=
    (Set.ordConnected_Icc).uIcc_subset hx0 hx
  have hint_deriv : IntervalIntegrable (fun t => deriv (f n) t) MeasureTheory.volume x0 x :=
    ((h_diff_cont n hn).mono huIcc_subset).intervalIntegrable
  have h_integral_sub :
      (∫ t in x0..x, deriv (f n) t) - (∫ t in x0..x, gExt t) =
        ∫ t in x0..x, (deriv (f n) t - gExt t) := by
    simpa using (intervalIntegral.integral_sub hint_deriv h_int_gExt).symm
  have hrewrite :
      f n x - (l + ∫ t in x0..x, gExt t) =
        (f n x0 - l) + ∫ t in x0..x, (deriv (f n) t - gExt t) := by
    calc
      f n x - (l + ∫ t in x0..x, gExt t)
          = (f n x - f n x0) + (f n x0 - l - ∫ t in x0..x, gExt t) := by ring
      _ = (∫ t in x0..x, deriv (f n) t) + (f n x0 - l - ∫ t in x0..x, gExt t) := by
            rw [hsub]
      _ = (f n x0 - l) + ((∫ t in x0..x, deriv (f n) t) - (∫ t in x0..x, gExt t)) := by ring
      _ = (f n x0 - l) + ∫ t in x0..x, (deriv (f n) t - gExt t) := by rw [h_integral_sub]
  calc
    dist (f n x) (l + ∫ t in x0..x, gExt t)
        = ‖(f n x0 - l) + ∫ t in x0..x, (deriv (f n) t - gExt t)‖ := by
          simpa [dist_eq_norm, hrewrite]
    _ ≤ ‖f n x0 - l‖ + ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ := norm_add_le _ _
    _ = dist (f n x0) l + ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ := by
          simp [dist_eq_norm]

/-- If continuously differentiable functions on a closed interval have uniformly convergent derivatives and converge at one basepoint, they converge uniformly to a differentiable function whose ordinary derivative is the derivative limit throughout the interval. -/
theorem uniformLimit_of_uniformlyConvergentDerivatives
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h_diff : ∀ n, 1 ≤ n → DifferentiableOn ℝ (f n) (Set.Icc a b))
    (h_diff_cont : ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (f n) x) (Set.Icc a b))
    (h_unif : TendstoUniformlyOn (fun n x => deriv (f n) x) g Filter.atTop (Set.Icc a b))
    (hx0 :
      ∃ x0 ∈ Set.Icc a b, ∃ l,
        Filter.Tendsto (fun n => f n x0) Filter.atTop (nhds l)) :
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn f f_lim Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, deriv f_lim x = g x :=
  by
    rcases hx0 with ⟨x0, hx0_mem, l, hx0_tendsto⟩
    have h_cont_g : ContinuousOn g (Set.Icc a b) :=
      h_unif.continuousOn
        (Filter.eventually_atTop.2 ⟨1, fun n hn => h_diff_cont n hn⟩).frequently
    let gIcc : Set.Icc a b → ℝ := fun x => g x
    have h_gIcc_cont : Continuous gIcc := by
      rw [continuousOn_iff_continuous_restrict] at h_cont_g
      simpa [gIcc] using h_cont_g
    let gExt : ℝ → ℝ := Set.IccExtend ha gIcc
    have h_gExt_cont : Continuous gExt :=
      (continuous_IccExtend_iff (a := a) (b := b) (h := ha) (f := gIcc)).2 h_gIcc_cont
    have h_gExt_eq : ∀ x ∈ Set.Icc a b, gExt x = g x := by
      intro x hx
      simpa [gExt, gIcc] using (Set.IccExtend_of_mem (h := ha) (f := gIcc) hx)
    let f_lim : ℝ → ℝ := fun x => l + ∫ t in x0..x, gExt t
    have h_hasDeriv_f_lim : ∀ x, HasDerivAt f_lim (gExt x) x := by
      intro x
      have hint : IntervalIntegrable gExt MeasureTheory.volume x0 x :=
        h_gExt_cont.intervalIntegrable x0 x
      have hmeas : StronglyMeasurableAtFilter gExt (nhds x) MeasureTheory.volume :=
        Continuous.stronglyMeasurableAtFilter h_gExt_cont MeasureTheory.volume (nhds x)
      have hcontAt : ContinuousAt gExt x := h_gExt_cont.continuousAt
      have hderivInt : HasDerivAt (fun u => ∫ t in x0..u, gExt t) (gExt x) x :=
        intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
      have hconst : HasDerivAt (fun _ : ℝ => l) 0 x := hasDerivAt_const x l
      have hsum : HasDerivAt (fun u => l + ∫ t in x0..u, gExt t) (0 + gExt x) x :=
        hconst.add hderivInt
      simpa [f_lim] using hsum
    refine ⟨f_lim, ?_, ?_, ?_⟩
    · intro x hx
      exact (h_hasDeriv_f_lim x).differentiableAt.differentiableWithinAt
    · refine Metric.tendstoUniformlyOn_iff.mpr ?_
      intro ε hε
      let δ : ℝ := ε / (2 * (b - a + 1))
      have hδ_pos : 0 < δ := by
        have hdenom_pos : 0 < 2 * (b - a + 1) := by linarith [ha]
        exact div_pos hε hdenom_pos
      have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
      have hδ_mul_le_half : δ * (b - a) ≤ ε / 2 := by
        have hstep : δ * (b - a) ≤ δ * (b - a + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hδ_nonneg
          linarith
        have hbap1_ne : b - a + 1 ≠ 0 := by linarith
        have hcalc : δ * (b - a + 1) = ε / 2 := by
          dsimp [δ]
          field_simp [hbap1_ne]
        exact hstep.trans (le_of_eq hcalc)
      have hbase : ∀ᶠ n : ℕ in Filter.atTop, dist (f n x0) l < ε / 2 := by
        have hε_half_pos : 0 < ε / 2 := by linarith
        have hball : Metric.ball l (ε / 2) ∈ nhds l :=
          Metric.ball_mem_nhds l hε_half_pos
        exact Filter.Tendsto.eventually_mem hx0_tendsto hball
      have hderiv_event :
          ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ Set.Icc a b, dist (g x) (deriv (f n) x) < δ :=
        (Metric.tendstoUniformlyOn_iff.mp h_unif) δ hδ_pos
      have hone : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
        Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩
      filter_upwards [hbase, hderiv_event, hone] with n hnBase hnDeriv hnOne x hx
      have h_int_gExt : IntervalIntegrable gExt MeasureTheory.volume x0 x :=
        h_gExt_cont.intervalIntegrable x0 x
      have hdist_bound :
          dist (f n x) (f_lim x) ≤
            dist (f n x0) l + ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ := by
        simpa [f_lim] using
          (UniformLimitsDeriv.dist_le_base_error_add_integral_error f gExt h_diff h_diff_cont hnOne
            hx0_mem hx h_int_gExt)
      have hderiv_norm_le : ∀ t ∈ Set.Icc a b, ‖deriv (f n) t - g t‖ ≤ δ := by
        intro t ht
        have hlt : dist (g t) (deriv (f n) t) < δ := hnDeriv t ht
        have hlt' : dist (deriv (f n) t) (g t) < δ := by simpa [dist_comm] using hlt
        exact le_of_lt (by simpa [dist_eq_norm] using hlt')
      have hIntLe :
          ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ ≤ δ * (b - a) :=
        UniformLimitsDeriv.integral_error_bound ha f g gExt h_gExt_eq
          hderiv_norm_le hδ_nonneg hx0_mem hx
      have hIntHalf : ‖∫ t in x0..x, (deriv (f n) t - gExt t)‖ ≤ ε / 2 :=
        hIntLe.trans hδ_mul_le_half
      have hsum : dist (f n x) (f_lim x) < ε := by
        have hsum_half : dist (f n x) (f_lim x) < ε / 2 + ε / 2 :=
          lt_of_le_of_lt hdist_bound (add_lt_add_of_lt_of_le hnBase hIntHalf)
        have hhalf : ε / 2 + ε / 2 = ε := by ring
        exact hhalf ▸ hsum_half
      simpa [dist_comm] using hsum
    · intro x hx
      have hderiv_eq : deriv f_lim x = gExt x := (h_hasDeriv_f_lim x).deriv
      rw [hderiv_eq, h_gExt_eq x hx]
