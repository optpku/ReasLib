/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.IntervalExtension
public import ReasLib.Analysis.Normed.SupNormOn
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import ReasLib.MeasureTheory.Integral.UniformConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Uniform limits of derivatives on closed intervals

Uniform convergence of derivatives on a real closed interval, together with
convergence at one point, gives uniform convergence of the functions. The
limit is reconstructed by integrating the limiting derivative from that
point. The same argument gives a version for within derivatives of
continuously differentiable functions. For a series, summable sup norms of
the derivatives give uniform convergence of the derivative series, and
convergence at one point then yields termwise differentiation.
-/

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
      rw [continuousOn_iff_continuous_domRestrict] at h_cont_g
      simpa [gIcc] using! h_cont_g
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

/-- Let `f (n + 1)` be differentiable on a nonempty real closed interval, with
continuous ordinary derivatives there. If the derivative sup norms are summable and the
series converges at one point of the interval, the partial sums converge uniformly on the
interval to a differentiable limit whose ordinary derivative is the sum of the derivative
series at every point of the interval. -/
theorem exists_uniformLimit_deriv_eq_tsum_of_summable_supNormOn
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (h_summable :
      Summable
        (fun n : ℕ =>
          supNormOn (Set.Icc a b) (fun x => deriv (f (n + 1)) x)))
    (hx0 : ∃ x0 ∈ Set.Icc a b, Summable (fun n : ℕ => f (n + 1) x0)) :
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn
          (fun N x => (Finset.range N).sum (fun n => f (n + 1) x)) f_lim
          Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b,
          deriv f_lim x = tsum (fun n : ℕ => deriv (f (n + 1)) x) :=
  by
    rcases hx0 with ⟨x0, hx0_mem, hx0_summable⟩
    let g : ℝ → ℝ := fun x => tsum (fun n : ℕ => deriv (f (n + 1)) x)
    have h_unif_derivSeries :
        TendstoUniformlyOn
          (fun N x => (Finset.range N).sum (fun n => deriv (f (n + 1)) x))
          g Filter.atTop (Set.Icc a b) := by
      exact tendstoUniformlyOn_tsum_nat_of_summable_supNormOn isCompact_Icc
        (fun n x => deriv (f (n + 1)) x) h_diff_cont h_summable
    let F : ℕ → ℝ → ℝ := derivPartialSumExtension ha f x0
    have h_diff_F : ∀ n, 1 ≤ n → DifferentiableOn ℝ (F n) (Set.Icc a b) := by
      intro n hn
      exact (differentiable_derivPartialSumExtension ha f h_diff_cont x0 n).differentiableOn
    have h_diff_cont_F :
        ∀ n, 1 ≤ n → ContinuousOn (fun x => deriv (F n) x) (Set.Icc a b) := by
      intro n hn
      exact (continuous_deriv_derivPartialSumExtension ha f h_diff_cont x0 n).continuousOn
    have h_unif_F :
        TendstoUniformlyOn (fun n x => deriv (F n) x) g Filter.atTop (Set.Icc a b) := by
      refine Metric.tendstoUniformlyOn_iff.mpr ?_
      intro ε hε
      have hraw :
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ x ∈ Set.Icc a b,
              dist (g x) ((Finset.range n).sum (fun k => deriv (f (k + 1)) x)) < ε :=
        (Metric.tendstoUniformlyOn_iff.mp h_unif_derivSeries) ε hε
      filter_upwards [hraw] with n hn x hx
      have hderiv_eq :
          deriv (F n) x = (Finset.range n).sum (fun k => deriv (f (k + 1)) x) := by
        exact deriv_derivPartialSumExtension_of_mem_Icc ha f h_diff_cont x0 n hx
      simpa [hderiv_eq] using hn x hx
    have hx0_tendsto :
        ∃ x0' ∈ Set.Icc a b, ∃ l,
          Filter.Tendsto (fun n => F n x0') Filter.atTop (nhds l) := by
      refine ⟨x0, hx0_mem, tsum (fun n : ℕ => f (n + 1) x0), ?_⟩
      simpa only [F, derivPartialSumExtension_base] using
        (hx0_summable.hasSum.tendsto_sum_nat)
    rcases
      uniformLimit_of_uniformlyConvergentDerivatives
        (a := a) (b := b) ha F g h_diff_F h_diff_cont_F h_unif_F hx0_tendsto with
      ⟨f_lim, h_diff_lim, h_unif_lifted, h_deriv_lim⟩
    refine ⟨f_lim, h_diff_lim, ?_, ?_⟩
    · refine Metric.tendstoUniformlyOn_iff.mpr ?_
      intro ε hε
      have hlift :
          ∀ᶠ n : ℕ in Filter.atTop,
            ∀ x ∈ Set.Icc a b,
              dist (f_lim x) (F n x) < ε :=
        (Metric.tendstoUniformlyOn_iff.mp h_unif_lifted) ε hε
      filter_upwards [hlift] with n hn x hx
      have hEq :
          F n x = (Finset.range n).sum (fun k => f (k + 1) x) := by
        exact derivPartialSumExtension_eq_sum_of_mem_Icc ha f h_diff h_diff_cont hx0_mem hx n
      simpa [hEq] using hn x hx
    · intro x hx
      simpa [g] using h_deriv_lim x hx

section

open Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

/-- On a closed interval, uniform convergence of the within derivatives of continuously differentiable functions and convergence at one basepoint imply uniform convergence to a continuously differentiable function with the given within derivative. -/
theorem exists_contDiffOn_tendstoUniformlyOn_of_derivWithin
    {a b : ℝ} (fSeq : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ)
    (hcont : ∀ n, ContDiffOn ℝ 1 (fSeq n) (Set.Icc a b))
    (hderiv : TendstoUniformlyOn
      (fun n x => derivWithin (fSeq n) (Set.Icc a b) x) g atTop (Set.Icc a b))
    (hc : c ∈ Set.Icc a b) (hval : ∃ l, Tendsto (fun n => fSeq n c) atTop (𝓝 l)) :
    ∃ f : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Set.Icc a b) ∧
        TendstoUniformlyOn fSeq f atTop (Set.Icc a b) ∧
          ∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x = g x := by
  classical
  obtain ⟨l, hl⟩ := hval
  have hab : a ≤ b := le_trans hc.1 hc.2
  by_cases hlt : a < b
  · have h_unique : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    have hcont_g : ContinuousOn g (Set.Icc a b) :=
      hderiv.continuousOn ((Filter.Eventually.of_forall fun n =>
        (hcont n).continuousOn_derivWithin h_unique (by simp)).frequently)
    let G := Set.IccExtend hab ((Set.Icc a b).domRestrict g)
    have hG : Continuous G := continuous_IccExtend_iff.mpr hcont_g.domRestrict
    have hGeq : Set.EqOn G g (Set.Icc a b) := fun x hx =>
      Set.IccExtend_of_mem (h := hab) _ hx
    let f : ℝ → ℝ := fun x => l + ∫ t in c..x, G t
    have hf_hasDeriv :
        ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (g x) (Set.Icc a b) x := by
      intro x hx
      have h := (intervalIntegral.integral_hasDerivAt_right
        (hG.intervalIntegrable c x)
        hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add l
      rw [← hGeq hx]
      exact h.hasDerivWithinAt
    have hf_deriv : ∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x = g x := by
      intro x hx
      exact (hf_hasDeriv x hx).derivWithin (h_unique.uniqueDiffWithinAt hx)
    have hf_diff : DifferentiableOn ℝ f (Set.Icc a b) := by
      intro x hx
      exact (hf_hasDeriv x hx).differentiableWithinAt
    have hcont_deriv : ContinuousOn (derivWithin f (Set.Icc a b)) (Set.Icc a b) := by
      have hEq : Set.EqOn (derivWithin f (Set.Icc a b)) g (Set.Icc a b) := by
        intro x hx
        exact hf_deriv x hx
      exact hcont_g.congr hEq
    have hf_contDiff : ContDiffOn ℝ 1 f (Set.Icc a b) := by
      exact (contDiffOn_one_iff_derivWithin h_unique).2 ⟨hf_diff, hcont_deriv⟩
    have hfSeq_eq :
        ∀ n, ∀ x ∈ Set.Icc a b,
          fSeq n x = fSeq n c +
            ∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t := by
      intro n x hx
      by_cases hcx : c = x
      · subst hcx
        simp
      have hsubset : Set.uIcc c x ⊆ Set.Icc a b := by
        intro t ht
        have hmin : a ≤ min c x := le_min hc.1 hx.1
        have hmax : max c x ≤ b := max_le hc.2 hx.2
        exact ⟨le_trans hmin ht.1, le_trans ht.2 hmax⟩
      have hcont_uIcc : ContDiffOn ℝ 1 (fSeq n) (Set.uIcc c x) :=
        (hcont n).mono hsubset
      have hFTC :
          ∫ t in c..x, derivWithin (fSeq n) (Set.uIcc c x) t =
            fSeq n x - fSeq n c := by
        simpa using
          (intervalIntegral.integral_derivWithin_uIcc_of_contDiffOn_uIcc
            (f := fSeq n) hcont_uIcc)
      have hunique_uIcc : UniqueDiffOn ℝ (Set.uIcc c x) := by
        by_cases hcx' : c ≤ x
        · have hlt' : c < x := lt_of_le_of_ne hcx' hcx
          simpa [Set.uIcc_of_le hcx'] using (uniqueDiffOn_Icc hlt')
        · have hlt' : x < c := lt_of_not_ge hcx'
          have hle' : x ≤ c := le_of_lt hlt'
          simpa [Set.uIcc_of_ge hle'] using (uniqueDiffOn_Icc hlt')
      have hEq :
          ∀ t ∈ Set.uIcc c x,
            derivWithin (fSeq n) (Set.uIcc c x) t =
              derivWithin (fSeq n) (Set.Icc a b) t := by
        intro t ht
        have hdiff :
            DifferentiableWithinAt ℝ (fSeq n) (Set.Icc a b) t := by
          have hcontWithin := (hcont n) t (hsubset ht)
          exact hcontWithin.differentiableWithinAt (by simp)
        exact derivWithin_subset hsubset (hunique_uIcc.uniqueDiffWithinAt ht) hdiff
      have hEq_ae :
          ∀ᵐ t ∂volume, t ∈ Set.uIoc c x →
            derivWithin (fSeq n) (Set.uIcc c x) t =
              derivWithin (fSeq n) (Set.Icc a b) t := by
        refine Filter.Eventually.of_forall ?_
        intro t ht
        have ht' : t ∈ Set.uIcc c x :=
          (Set.uIoc_subset_uIcc (a := c) (b := x)) ht
        exact hEq t ht'
      have hIntEq :
          ∫ t in c..x, derivWithin (fSeq n) (Set.uIcc c x) t =
            ∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t := by
        exact intervalIntegral.integral_congr_ae hEq_ae
      calc
        fSeq n x =
            fSeq n c + ∫ t in c..x, derivWithin (fSeq n) (Set.uIcc c x) t := by
          linarith
        _ = fSeq n c + ∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t := by
          simp [hIntEq]
    have hunif : TendstoUniformlyOn fSeq f atTop (Set.Icc a b) := by
      refine (Metric.tendstoUniformlyOn_iff).2 ?_
      intro ε hε
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hε2 : 0 < ε / 2 := by linarith
      have hC : 0 < ε / (2 * (b - a)) := by
        have hden : 0 < 2 * (b - a) := by nlinarith [hba]
        exact div_pos hε hden
      have hval' : ∀ᶠ n in atTop, |fSeq n c - l| < ε / 2 := by
        have h :=
          (tendsto_atTop_nhds.1 hl) (Metric.ball l (ε / 2))
            (by simpa [Metric.mem_ball] using hε2) Metric.isOpen_ball
        rcases h with ⟨N, hN⟩
        refine (eventually_atTop.2 ⟨N, ?_⟩)
        intro n hn
        have hmem := hN n hn
        have hdist : dist (fSeq n c) l < ε / 2 := by
          simpa [Metric.mem_ball] using hmem
        simpa [Real.dist_eq, abs_sub_comm] using hdist
      have hderiv' :
          ∀ᶠ n in atTop, ∀ x ∈ Set.Icc a b,
            |g x - derivWithin (fSeq n) (Set.Icc a b) x| < ε / (2 * (b - a)) := by
        have h := (Metric.tendstoUniformlyOn_iff.mp hderiv) (ε / (2 * (b - a))) hC
        refine h.mono ?_
        intro n hn x hx
        have hdist := hn x hx
        simpa [Real.dist_eq, abs_sub_comm] using hdist
      refine (hval'.and hderiv').mono ?_
      intro n hn x hx
      have hsubset : Set.uIcc c x ⊆ Set.Icc a b := by
        intro t ht
        have hmin : a ≤ min c x := le_min hc.1 hx.1
        have hmax : max c x ≤ b := max_le hc.2 hx.2
        exact ⟨le_trans hmin ht.1, le_trans ht.2 hmax⟩
      have hcont_uIcc : ContinuousOn g (Set.uIcc c x) := hcont_g.mono hsubset
      have hInt_g : IntervalIntegrable g volume c x :=
        hcont_uIcc.intervalIntegrable (μ := volume)
      have hcont_deriv_n :
          ContinuousOn (fun t => derivWithin (fSeq n) (Set.Icc a b) t) (Set.Icc a b) :=
        (hcont n).continuousOn_derivWithin h_unique (by simp)
      have hInt_deriv :
          IntervalIntegrable (fun t => derivWithin (fSeq n) (Set.Icc a b) t) volume c x := by
        have hcont_uIcc' : ContinuousOn
            (fun t => derivWithin (fSeq n) (Set.Icc a b) t) (Set.uIcc c x) :=
          hcont_deriv_n.mono hsubset
        exact hcont_uIcc'.intervalIntegrable (μ := volume)
      have hInt_sub :
          (∫ t in c..x, g t) - (∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t) =
            ∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t) := by
        simpa [sub_eq_add_neg] using
          (intervalIntegral.integral_sub hInt_g hInt_deriv).symm
      have hbound_int :
          |∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)| ≤
            (ε / (2 * (b - a))) * |x - c| := by
        have hbound' :
            ‖∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)‖ ≤
              (ε / (2 * (b - a))) * |x - c| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
          intro t ht
          have ht' : t ∈ Set.Icc a b := hsubset
            ((Set.uIoc_subset_uIcc (a := c) (b := x)) ht)
          have hgt := hn.2 t ht'
          have hgt' : ‖g t - derivWithin (fSeq n) (Set.Icc a b) t‖ ≤
              ε / (2 * (b - a)) := by
            exact le_of_lt (by simpa [Real.norm_eq_abs] using hgt)
          exact hgt'
        simpa [Real.norm_eq_abs] using hbound'
      have hxc : |x - c| ≤ b - a := by
        exact abs_sub_le_of_le_of_le hx.1 hx.2 hc.1 hc.2
      have hposC : 0 ≤ ε / (2 * (b - a)) := le_of_lt hC
      have hbound_int' :
          |∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)| ≤ ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hxc hposC
        have hmul' :
            (ε / (2 * (b - a))) * |x - c| ≤ (ε / (2 * (b - a))) * (b - a) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
        have hmul'' :
            (ε / (2 * (b - a))) * (b - a) = ε / 2 := by
          have hne : b - a ≠ 0 := by linarith [hlt]
          field_simp [hne, mul_comm, mul_left_comm, mul_assoc]
        exact le_trans hbound_int (by simpa [hmul''] using hmul')
      have hdiff :
          |f x - fSeq n x| ≤
            |l - fSeq n c| +
              |∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)| := by
        have hseq := hfSeq_eq n x hx
        calc
          |f x - fSeq n x| =
              |(l + ∫ t in c..x, g t) -
                (fSeq n c + ∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t)| := by
            have hGint : (∫ t in c..x, G t) = ∫ t in c..x, g t :=
              intervalIntegral.integral_congr fun t ht => hGeq (hsubset ht)
            simp only [f, hGint, hseq]
          _ =
              |(l - fSeq n c) +
                ((∫ t in c..x, g t) -
                  (∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t))| := by
            ring_nf
          _ ≤
              |l - fSeq n c| +
                |(∫ t in c..x, g t) -
                  (∫ t in c..x, derivWithin (fSeq n) (Set.Icc a b) t)| := by
            exact abs_add_le _ _
          _ =
              |l - fSeq n c| +
                |∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)| := by
            simp [hInt_sub]
      have hsum :
          |l - fSeq n c| +
            |∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)| < ε := by
        have hsum' :
            |l - fSeq n c| +
              |∫ t in c..x, (g t - derivWithin (fSeq n) (Set.Icc a b) t)| <
                ε / 2 + ε / 2 :=
          add_lt_add_of_lt_of_le (by simpa [abs_sub_comm] using hn.1) hbound_int'
        have hsum'' : ε / 2 + ε / 2 = ε := by ring
        simpa [hsum''] using hsum'
      have hdist : dist (f x) (fSeq n x) < ε := by
        have h := lt_of_le_of_lt hdiff hsum
        simpa [Real.dist_eq] using h
      exact hdist
    refine ⟨f, hf_contDiff, hunif, hf_deriv⟩
  · have hEq : a = b := le_antisymm hab (le_of_not_gt hlt)
    have hc_eq : c = a := by
      have hc' : c ∈ Set.Icc a a := by simpa [hEq] using hc
      simpa [Set.Icc_self] using hc'
    have hnot_acc : ¬ AccPt a (𝓟 (Set.Icc a b)) := by
      intro hacc
      have : (⊥ : Filter ℝ).NeBot := by
        simpa [hEq, Set.Icc_self] using (accPt_principal_iff_nhdsWithin.mp hacc)
      exact (not_neBot.mpr rfl) this
    have hderiv_zero :
        ∀ n, derivWithin (fSeq n) (Set.Icc a b) a = 0 := by
      intro n
      exact derivWithin_zero_of_not_accPt hnot_acc
    have hg_zero : g a = 0 := by
      have hpoint :
          Tendsto (fun n => derivWithin (fSeq n) (Set.Icc a b) a) atTop (𝓝 (g a)) := by
        have hab' : a ≤ b := by simp [hEq]
        exact hderiv.tendsto_at (Set.left_mem_Icc.2 hab')
      have hpoint0 :
          Tendsto (fun n => derivWithin (fSeq n) (Set.Icc a b) a) atTop (𝓝 (0 : ℝ)) := by
        refine (tendsto_congr ?_).2 tendsto_const_nhds
        intro n
        simpa using hderiv_zero n
      exact tendsto_nhds_unique hpoint hpoint0
    let f : ℝ → ℝ := fun _ => l
    have hf_contDiff : ContDiffOn ℝ 1 f (Set.Icc a b) := by
      simpa using (contDiffOn_const (s := Set.Icc a b) (c := l))
    have hunif : TendstoUniformlyOn fSeq f atTop (Set.Icc a b) := by
      refine (Metric.tendstoUniformlyOn_iff).2 ?_
      intro ε hε
      have hl' : Tendsto (fun n => fSeq n a) atTop (𝓝 l) := by
        simpa [hc_eq] using hl
      have h :=
        (tendsto_atTop_nhds.1 hl') (Metric.ball l ε) (by simpa [Metric.mem_ball] using hε)
          Metric.isOpen_ball
      rcases h with ⟨N, hN⟩
      refine (eventually_atTop.2 ⟨N, ?_⟩)
      intro n hn x hx
      have hx' : x = a := by
        have hx'' : x ∈ Set.Icc a a := by simpa [hEq] using hx
        simpa [Set.Icc_self] using hx''
      have hmem := hN n hn
      have hdist : dist (fSeq n a) l < ε := by
        simpa [Metric.mem_ball] using hmem
      simpa [f, hx', dist_comm] using hdist
    have hf_deriv : ∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x = g x := by
      intro x hx
      have hx' : x = a := by
        have hx'' : x ∈ Set.Icc a a := by simpa [hEq] using hx
        simpa [Set.Icc_self] using hx''
      have hderivf : derivWithin f (Set.Icc a b) a = 0 := by
        exact derivWithin_zero_of_not_accPt hnot_acc
      simp [hx', hg_zero, hderivf]
    exact ⟨f, hf_contDiff, hunif, hf_deriv⟩

end

end
