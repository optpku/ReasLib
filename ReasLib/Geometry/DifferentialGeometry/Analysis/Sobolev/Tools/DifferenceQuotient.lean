/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Sobolev.Translation
import ReasLib.Probability.Moments.Variance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tools.Convolution

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def diffQuot (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x =>
    if h = 0 then 0 else
      (v (x + h • EuclideanSpace.single i 1) - v x) / h

noncomputable def translate (i : Fin d) (h : ℝ) (v : E → ℝ) : E → ℝ :=
  fun x => v (x + h • EuclideanSpace.single i 1)

omit [NeZero d] in
@[simp] lemma translate_zero_h (i : Fin d) (v : E → ℝ) :
    translate i 0 v = v := by
  ext x
  simp [translate]

omit [NeZero d] in
@[simp] lemma diffQuot_zero_h (i : Fin d) (v : E → ℝ) :
    diffQuot i 0 v = 0 := by
  ext x
  simp [diffQuot]

omit [NeZero d] in
lemma diffQuot_apply_of_ne (i : Fin d) {h : ℝ} (hh : h ≠ 0) (v : E → ℝ)
    (x : E) :
    diffQuot i h v x =
      (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
  simp [diffQuot, hh]

omit [NeZero d] in
lemma diffQuot_eq_translate_sub_div (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (v : E → ℝ) :
    diffQuot i h v = fun x => (translate i h v x - v x) / h := by
  ext x
  simp [diffQuot, translate, hh]

omit [NeZero d] in
@[simp] lemma translate_add (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    translate i h (v + w) = translate i h v + translate i h w := by
  ext x
  simp [translate, Pi.add_apply]

omit [NeZero d] in
@[simp] lemma translate_sub (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    translate i h (v - w) = translate i h v - translate i h w := by
  ext x
  simp [translate, Pi.sub_apply]

omit [NeZero d] in
@[simp] lemma translate_smul (i : Fin d) (h c : ℝ) (v : E → ℝ) :
    translate i h (c • v) = c • translate i h v := by
  ext x
  simp [translate, Pi.smul_apply]

omit [NeZero d] in
@[simp] lemma translate_neg (i : Fin d) (h : ℝ) (v : E → ℝ) :
    translate i h (-v) = -translate i h v := by
  ext x
  simp [translate, Pi.neg_apply]

omit [NeZero d] in
@[simp] lemma translate_zero (i : Fin d) (h : ℝ) :
    translate i h (0 : E → ℝ) = 0 := by
  ext x
  simp [translate]

omit [NeZero d] in
@[simp] lemma diffQuot_add (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    diffQuot i h (v + w) = diffQuot i h v + diffQuot i h w := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.add_apply]
    ring

omit [NeZero d] in
@[simp] lemma diffQuot_smul (i : Fin d) (h c : ℝ) (v : E → ℝ) :
    diffQuot i h (c • v) = c • diffQuot i h v := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    ring

omit [NeZero d] in
@[simp] lemma diffQuot_sub (i : Fin d) (h : ℝ) (v w : E → ℝ) :
    diffQuot i h (v - w) = diffQuot i h v - diffQuot i h w := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.sub_apply]
    ring

omit [NeZero d] in
@[simp] lemma diffQuot_zero (i : Fin d) (h : ℝ) :
    diffQuot i h (0 : E → ℝ) = 0 := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp [diffQuot, hh]

omit [NeZero d] in
@[simp] lemma diffQuot_neg (i : Fin d) (h : ℝ) (v : E → ℝ) :
    diffQuot i h (-v) = -diffQuot i h v := by
  ext x
  by_cases hh : h = 0
  · simp [diffQuot, hh]
  · simp only [diffQuot, hh, ↓reduceIte, Pi.neg_apply]
    ring

omit [NeZero d] in
lemma measurable_translate (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Measurable v) :
    Measurable (translate i h v) := by
  have hadd : Measurable (fun x : E => x + h • EuclideanSpace.single i 1) :=
    measurable_id.add_const _
  exact hv.comp hadd

omit [NeZero d] in
lemma measurable_diffQuot (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Measurable v) :
    Measurable (diffQuot i h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact measurable_const
  · have hT : Measurable (fun x : E => v (x + h • EuclideanSpace.single i 1)) :=
      measurable_translate (d := d) i h hv
    have hd : Measurable (fun x : E =>
        (v (x + h • EuclideanSpace.single i 1) - v x) / h) :=
      ((hT.sub hv).div_const h)
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma continuous_translate (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Continuous v) : Continuous (translate i h v) := by
  have hadd : Continuous (fun x : E => x + h • EuclideanSpace.single i 1) :=
    continuous_id.add continuous_const
  exact hv.comp hadd

omit [NeZero d] in
lemma continuous_diffQuot_of_continuous (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Continuous v) : Continuous (diffQuot i h v) := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact continuous_const
  · have hT : Continuous (fun x : E => v (x + h • EuclideanSpace.single i 1)) :=
      continuous_translate (d := d) i h hv
    have hd : Continuous
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h) :=
      (hT.sub hv).div_const h
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma aestronglyMeasurable_diffQuot
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : AEStronglyMeasurable v volume) :
    AEStronglyMeasurable (diffQuot i h v) volume := by
  by_cases hh : h = 0
  · subst hh
    rw [diffQuot_zero_h]
    exact aestronglyMeasurable_const
  · have hMP : MeasurePreserving
        (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
      measurePreserving_add_right volume _
    have hT : AEStronglyMeasurable
        (fun x : E => v (x + h • EuclideanSpace.single i 1)) volume :=
      hv.comp_measurePreserving hMP
    have hd : AEStronglyMeasurable
        (fun x : E => (v (x + h • EuclideanSpace.single i 1) - v x) / h)
        volume := by
      have hSub : AEStronglyMeasurable
          (fun x : E => v (x + h • EuclideanSpace.single i 1) - v x) volume :=
        hT.sub hv
      have heq_div :
          (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) / h) =
            (fun x : E =>
              (v (x + h • EuclideanSpace.single i 1) - v x) * h⁻¹) := by
        funext x; rw [div_eq_mul_inv]
      rw [heq_div]
      exact hSub.mul_const h⁻¹
    have heq : diffQuot i h v =
        fun x => (v (x + h • EuclideanSpace.single i 1) - v x) / h := by
      ext x; simp [diffQuot, hh]
    rw [heq]; exact hd

omit [NeZero d] in
lemma tendsto_diffQuot_of_contDiff
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) (x : E) :
    Tendsto (fun h : ℝ => diffQuot i h v x) (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ v x) (EuclideanSpace.single i 1))) := by
  have hdiff : Differentiable ℝ v := hv.differentiable_one
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hLineDiff :
      HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have h_smulRight : HasDerivAt (fun s : ℝ => s • e) e 0 := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const e
    simpa using h_smulRight.const_add x
  have hv_at : HasFDerivAt v (fderiv ℝ v x) x :=
    (hdiff x).hasFDerivAt
  have hComp :
      HasDerivAt (fun t : ℝ => v (x + t • e))
        ((fderiv ℝ v x) e) 0 := by
    have : x + (0 : ℝ) • e = x := by simp
    have hv_at_at0 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • e) := by
      rw [this]; exact hv_at
    exact hv_at_at0.comp_hasDerivAt 0 hLineDiff
  have hpre :
      Tendsto (fun t : ℝ =>
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
          (fun s : ℝ => v (x + s • e)) 0))
        (𝓝[≠] 0)
        (𝓝 ((fderiv ℝ v x) e)) :=
    hComp.tendsto_slope_zero
  have hCong :
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • ((fun s : ℝ => v (x + s • e)) (0 + t) -
              (fun s : ℝ => v (x + s • e)) 0) =
          diffQuot i t v x := by
    refine eventually_nhdsWithin_iff.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht0 : t ≠ 0 := ht
    change t⁻¹ • (v (x + (0 + t) • e) - v (x + (0 : ℝ) • e)) = diffQuot i t v x
    have h0 : x + (0 : ℝ) • e = x := by simp
    have h1 : (0 : ℝ) + t = t := by ring
    simp only [h0, h1, smul_eq_mul, diffQuot, ht0, ↓reduceIte, e]
    rw [div_eq_inv_mul]
  exact hpre.congr' hCong

omit [NeZero d] in
private lemma measurePreserving_translate (i : Fin d) (h : ℝ) :
    MeasurePreserving
      (fun x : E => x + h • EuclideanSpace.single i 1) volume volume :=
  measurePreserving_add_right volume _

omit [NeZero d] in
lemma memLp_translate
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (translate i h v) p volume := by
  have hMP := measurePreserving_translate (d := d) i h
  rw [memLp_iff]
  unfold translate
  have h_eq :
      eLpNorm (fun x : E => v (x + h • EuclideanSpace.single i 1)) p volume =
        eLpNorm v p volume :=
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hMP
  rw [h_eq]; exact hv.eLpNorm_lt_top

omit [NeZero d] in
theorem memLp_diffQuot
    {p : ℝ≥0∞} (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v p volume) :
    MemLp (diffQuot i h v) p volume := by
  by_cases hh : h = 0
  · subst h
    rw [diffQuot_zero_h]
    exact MemLp.zero
  · rw [diffQuot_eq_translate_sub_div i hh]
    simpa only [Pi.sub_apply, div_eq_mul_inv] using
      ((memLp_translate i h hv).sub hv).mul_const h⁻¹

omit [NeZero d] in
theorem memLp_diffQuot_restrict
    {p : ℝ≥0∞} {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    {u : E → ℝ} (hu : MemLp u p (volume.restrict Ω)) (k : Fin d) (s : ℝ)
    (hKΩ : cthickening |s| K ⊆ Ω) :
    MemLp (diffQuot k s u) p (volume.restrict K) := by
  by_cases hs : s = 0
  · subst s
    rw [diffQuot_zero_h]
    exact MemLp.zero
  have hu0 := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hu
  have hdq : MemLp (diffQuot k s (Ω.indicator u)) p volume := by
    rw [diffQuot_eq_translate_sub_div k hs]
    convert ((memLp_translate k s hu0).sub hu0).const_mul s⁻¹ using 1
    ext x
    simp only [Pi.sub_apply, div_eq_inv_mul]
  apply (hdq.restrict K).ae_eq
  filter_upwards [ae_restrict_mem hK] with x hx
  have hxΩ := hKΩ (self_subset_cthickening _ hx)
  have hxshift : x + s • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
    apply hKΩ
    apply closedBall_subset_cthickening hx |s|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  simp only [diffQuot_apply_of_ne k hs, indicator_of_mem hxΩ,
    indicator_of_mem hxshift]

omit [NeZero d] in
lemma integrable_translate
    (i : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : Integrable v volume) :
    Integrable (translate i h v) volume := by
  have hMP := measurePreserving_translate (d := d) i h
  exact hMP.integrable_comp_of_integrable hv

omit [NeZero d] in
private lemma holder_two_two : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
  constructor
  rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
  rw [ENNReal.inv_two_add_inv_two]

omit [NeZero d] in
lemma integrable_mul_of_memLp_two
    {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) volume := by
  have := holder_two_two
  have h := MemLp.integrable_mul (μ := (volume : Measure E))
    (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hf hg
  exact h.congr (Filter.Eventually.of_forall fun _ => rfl)

omit [NeZero d] in
theorem integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
    (i : Fin d) {h : ℝ} (hh : h ≠ 0) {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, diffQuot i h f x * g x ∂(volume : Measure E) =
      -∫ x, f x * diffQuot i (-h) g x ∂(volume : Measure E) := by
  set e : E := EuclideanSpace.single i (1 : ℝ) with he
  have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
  have hfg_int : Integrable (fun x => f x * g x) volume :=
    integrable_mul_of_memLp_two (d := d) hf hg
  have hf_translate_memLp : MemLp (translate i h f) 2 volume :=
    memLp_translate (d := d) (p := 2) i h hf
  have hg_translate_memLp : MemLp (translate i (-h) g) 2 volume :=
    memLp_translate (d := d) (p := 2) i (-h) hg
  have hf_translate_int :
      Integrable (fun x => translate i h f x * g x) volume :=
    integrable_mul_of_memLp_two (d := d) hf_translate_memLp hg
  have hg_translate_int :
      Integrable (fun x => f x * translate i (-h) g x) volume :=
    integrable_mul_of_memLp_two (d := d) hf hg_translate_memLp
  have hLHS_pointwise : ∀ x : E,
      diffQuot i h f x * g x =
        (translate i h f x * g x - f x * g x) / h := by
    intro x
    rw [diffQuot_apply_of_ne (d := d) i hh f x]
    change (f (x + h • e) - f x) / h * g x =
      (translate i h f x * g x - f x * g x) / h
    change (f (x + h • e) - f x) / h * g x =
      (f (x + h • e) * g x - f x * g x) / h
    rw [div_mul_eq_mul_div, sub_mul]
  have hRHS_pointwise : ∀ x : E,
      f x * diffQuot i (-h) g x =
        (f x * translate i (-h) g x - f x * g x) / (-h) := by
    intro x
    rw [diffQuot_apply_of_ne (d := d) i hnh g x]
    change f x * ((g (x + (-h) • e) - g x) / (-h)) =
      (f x * translate i (-h) g x - f x * g x) / (-h)
    change f x * ((g (x + (-h) • e) - g x) / (-h)) =
      (f x * g (x + (-h) • e) - f x * g x) / (-h)
    rw [mul_div_assoc', mul_sub]
  have hLHS_decomp :
      ∫ x, diffQuot i h f x * g x ∂(volume : Measure E) =
        ((∫ x, translate i h f x * g x ∂(volume : Measure E)) -
            ∫ x, f x * g x ∂(volume : Measure E)) / h := by
    have heq_fun : (fun x => diffQuot i h f x * g x) =
        (fun x => (translate i h f x * g x - f x * g x) / h) := by
      ext x; exact hLHS_pointwise x
    rw [heq_fun, integral_div, integral_sub hf_translate_int hfg_int]
  have hRHS_decomp :
      ∫ x, f x * diffQuot i (-h) g x ∂(volume : Measure E) =
        ((∫ x, f x * translate i (-h) g x ∂(volume : Measure E)) -
            ∫ x, f x * g x ∂(volume : Measure E)) / (-h) := by
    have heq_fun : (fun x => f x * diffQuot i (-h) g x) =
        (fun x => (f x * translate i (-h) g x - f x * g x) / (-h)) := by
      ext x; exact hRHS_pointwise x
    rw [heq_fun, integral_div, integral_sub hg_translate_int hfg_int]
  have h_subst :
      ∫ x, f (x + h • e) * g x ∂(volume : Measure E) =
        ∫ x, f x * g (x + (-h) • e) ∂(volume : Measure E) := by
    have hint :=
      integral_add_right_eq_self
        (μ := (volume : Measure E))
        (f := fun x : E => f (x + h • e) * g x)
        ((-h) • e)
    have hsimp : ∀ x : E,
        f ((x + (-h) • e) + h • e) * g (x + (-h) • e) =
          f x * g (x + (-h) • e) := by
      intro x
      have hsmul : (-h) • e + h • e = (0 : E) := by
        rw [← add_smul]; simp
      have hcoll : (x + (-h) • e) + h • e = x := by
        rw [add_assoc, hsmul, add_zero]
      rw [hcoll]
    rw [show (∫ x, f (x + h • e) * g x ∂(volume : Measure E)) =
        ∫ x, f ((x + (-h) • e) + h • e) * g (x + (-h) • e)
          ∂(volume : Measure E) from hint.symm]
    refine integral_congr_ae ?_
    filter_upwards with x using hsimp x
  have hLHS_subst :
      ∫ x, translate i h f x * g x ∂(volume : Measure E) =
        ∫ x, f x * translate i (-h) g x ∂(volume : Measure E) := by
    have h1 :
        ∫ x, translate i h f x * g x ∂(volume : Measure E) =
          ∫ x, f (x + h • e) * g x ∂(volume : Measure E) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      change f (x + h • EuclideanSpace.single i 1) * g x = f (x + h • e) * g x
      rfl
    have h2 :
        ∫ x, f x * translate i (-h) g x ∂(volume : Measure E) =
          ∫ x, f x * g (x + (-h) • e) ∂(volume : Measure E) := by
      refine integral_congr_ae ?_
      filter_upwards with x
      change f x * g (x + (-h) • EuclideanSpace.single i 1) =
        f x * g (x + (-h) • e)
      rfl
    rw [h1, h2, h_subst]
  rw [hLHS_decomp, hRHS_decomp, hLHS_subst]
  rw [div_neg, neg_neg]

omit [NeZero d] in
lemma diffQuot_eq_integral_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    diffQuot i h v x =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) := by
  rw [diffQuot_apply_of_ne i hh]
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    hv.inv_smul_sub_eq_integral_fderiv_segment x (EuclideanSpace.single i 1) hh

omit [NeZero d] in
lemma sq_diffQuot_le_integral_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    (x : E) :
    (diffQuot i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        ((fderiv ℝ v (x + (s * h) • EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1)) ^ 2 := by
  let e : E := EuclideanSpace.single i 1
  have hc : Continuous (fun s : ℝ => (fderiv ℝ v (x + (s * h) • e)) e) :=
    ((hv.continuous_fderiv one_ne_zero).comp
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply
      continuous_const
  let : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  rw [diffQuot_eq_integral_partialDeriv hv i hh]
  exact ProbabilityTheory.sq_integral_le_integral_sq
    ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (hc.pow 2).integrableOn_Ioc)

omit [NeZero d] in
@[deprecated_arg hΩ _hΩ (since := "2026-12-15"),
  deprecated_arg hΩ' _hΩ' (since := "2026-12-15")]
lemma sq_diffQuot_le_integral_indicator
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0)
    {Ω : Set E} (_hΩ : MeasurableSet Ω)
    {Ω' : Set E} (_hΩ' : MeasurableSet Ω')
    (h_admissible : ∀ x ∈ Ω', ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      x + (s * h) • EuclideanSpace.single i 1 ∈ Ω)
    (x : E) (hx : x ∈ Ω') :
    (diffQuot i h v x) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        Ω.indicator (fun y => ((fderiv ℝ v y) (EuclideanSpace.single i 1)) ^ 2)
          (x + (s * h) • EuclideanSpace.single i 1) := by
  refine (sq_diffQuot_le_integral_sq_partialDeriv hv i hh x).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [indicator_of_mem (h_admissible x hx s hs)]

omit [NeZero d] in
/-- Only the translated segments starting in the smaller set must lie in the larger set. -/
theorem lintegral_enorm_sq_diffQuot_le_lintegral_enorm_sq_partialDeriv_local
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (k : Fin d) {h : ℝ} (hh : h ≠ 0)
    {Ω' Ω'' : Set E}
    (hΩ' : MeasurableSet Ω')
    (h_admissible : ∀ x ∈ Ω'', ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      x + (s * h) • EuclideanSpace.single k 1 ∈ Ω') :
    ∫⁻ x in Ω'',
      (‖diffQuot k h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E) ≤
    ∫⁻ y in Ω',
      (‖(fderiv ℝ v y) (EuclideanSpace.single k 1)‖ₑ : ℝ≥0∞) ^ 2
      ∂(volume : Measure E) := by
  let e : E := EuclideanSpace.single k 1
  have hd : Continuous (fun y => fderiv ℝ v y e) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ha : Continuous (fun t : ℝ => (t * h) • e) :=
    (continuous_id.mul continuous_const).smul continuous_const
  simp_rw [diffQuot_eq_integral_partialDeriv hv k hh]
  exact hd.lintegral_enorm_sq_integral_translate_le ha hΩ' h_admissible

omit [NeZero d] in
theorem lintegral_enorm_sq_diffQuot_le_lintegral_enorm_sq_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ∫⁻ x : E, (‖diffQuot i h v x‖ₑ : ℝ≥0∞) ^ 2 ∂(volume : Measure E) ≤
      ∫⁻ y : E,
        (‖(fderiv ℝ v y) (EuclideanSpace.single i 1)‖ₑ : ℝ≥0∞) ^ 2
        ∂(volume : Measure E) := by
  simpa only [Measure.restrict_univ] using
    lintegral_enorm_sq_diffQuot_le_lintegral_enorm_sq_partialDeriv_local hv i hh
      (Ω'' := univ) MeasurableSet.univ (fun _ _ _ _ => mem_univ _)

omit [NeZero d] in
theorem eLpNorm_diffQuot_le_eLpNorm_partialDeriv
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin d) {h : ℝ} (hh : h ≠ 0) :
    eLpNorm (diffQuot i h v) 2 (volume : Measure E) ≤
      eLpNorm (fun y =>
        (fderiv ℝ v y) (EuclideanSpace.single i 1)) 2 (volume : Measure E) := by
  exact (eLpNorm_two_le_iff_lintegral
    (continuous_diffQuot_of_continuous i h hv.continuous).aestronglyMeasurable
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable).mpr
    (lintegral_enorm_sq_diffQuot_le_lintegral_enorm_sq_partialDeriv hv i hh)

omit [NeZero d] in
private lemma diffQuot_bound_of_lipschitz
    {φ : E → ℝ} (hφ_C1 : ContDiff ℝ 1 φ) (hφ_support : HasCompactSupport φ)
    (i : Fin d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : ℝ, ∀ x : E, |diffQuot i h φ x| ≤ L := by
  obtain ⟨L, hL_nn, hLip⟩ :=
    lipschitz_of_contDiff_compactSupport (d := d) hφ_C1 hφ_support
  refine ⟨L, hL_nn, fun h x => ?_⟩
  by_cases hh : h = 0
  · rw [hh, diffQuot_zero_h]; simpa using hL_nn
  · rw [diffQuot_apply_of_ne (d := d) i hh φ x]
    have hLip_apply :
        ‖φ (x + h • EuclideanSpace.single i 1) - φ x‖ ≤
          L * ‖x + h • EuclideanSpace.single i 1 - x‖ := hLip _ _
    have hsimp : x + h • EuclideanSpace.single i 1 - x =
        h • EuclideanSpace.single i 1 := by
      rw [add_sub_cancel_left]
    rw [hsimp] at hLip_apply
    have hsing_norm :
        ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by simp
    have hnorm_smul :
        ‖h • EuclideanSpace.single i (1 : ℝ)‖ = |h| := by
      rw [norm_smul, hsing_norm, mul_one, Real.norm_eq_abs]
    rw [hnorm_smul] at hLip_apply
    rw [abs_div]
    have habs_h : 0 < |h| := abs_pos.mpr hh
    rw [div_le_iff₀ habs_h]
    have h_lhs_norm :
        |φ (x + h • EuclideanSpace.single i 1) - φ x| =
          ‖φ (x + h • EuclideanSpace.single i 1) - φ x‖ :=
      (Real.norm_eq_abs _).symm
    rw [h_lhs_norm]
    exact hLip_apply

omit [NeZero d] in
theorem hasWeakPartialDeriv_of_diffQuot_tendsto_inner
    (i : Fin d) {v g : E → ℝ}
    (hv_memLp : MemLp v 2 (volume : Measure E))
    {hₙ : ℕ → ℝ} (hₙ_ne : ∀ n, hₙ n ≠ 0)
    (h_weak :
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Tendsto (fun n =>
          ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E))
          atTop
          (𝓝 (∫ x, g x * φ x ∂(volume : Measure E))))
    (h_dual :
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        Tendsto (fun n =>
          ∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E))
          atTop
          (𝓝 (∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
            ∂(volume : Measure E)))) :
    DeGiorgi.HasWeakPartialDeriv i g v Set.univ := by
  intro φ hφ_smooth hφ_support _
  have hφ_C1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by norm_cast)
  have hφ_memLp : MemLp φ 2 volume :=
    hφ_smooth.continuous.memLp_of_hasCompactSupport hφ_support
  have hIBP : ∀ n : ℕ,
      ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E) =
        -∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E) := by
    intro n
    exact integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
      (d := d) i (hₙ_ne n) hv_memLp hφ_memLp
  have hRHS_inner_tendsto :
      Tendsto (fun n =>
        ∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E))
        atTop
        (𝓝 (∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          ∂(volume : Measure E))) :=
    h_dual φ hφ_smooth hφ_support
  have hIBP_RHS_tendsto :
      Tendsto (fun n =>
        -∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E))
        atTop
        (𝓝 (-∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          ∂(volume : Measure E))) :=
    hRHS_inner_tendsto.neg
  have hLHS_tendsto :
      Tendsto (fun n =>
        ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E))
        atTop
        (𝓝 (∫ x, g x * φ x ∂(volume : Measure E))) :=
    h_weak φ hφ_smooth hφ_support
  have hLHS_eq_RHS_tendsto :
      Tendsto (fun n =>
        ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E))
        atTop
        (𝓝 (-∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
          ∂(volume : Measure E))) := by
    have heq :
        (fun n =>
            ∫ x, diffQuot i (hₙ n) v x * φ x ∂(volume : Measure E)) =
          fun n =>
            -∫ x, v x * diffQuot i (-(hₙ n)) φ x ∂(volume : Measure E) := by
      funext n; exact hIBP n
    rw [heq]
    exact hIBP_RHS_tendsto
  have h_eq_limits :=
    tendsto_nhds_unique hLHS_tendsto hLHS_eq_RHS_tendsto
  change ∫ x in Set.univ, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Set.univ, g x * φ x
  rw [setIntegral_univ, setIntegral_univ]
  linarith [h_eq_limits]

end DifferentialGeometry.Analysis.Sobolev
