/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Estimates along a segment for a finite-dimensional Lipschitz map

An exceptional set in Rademacher's theorem may contain the whole segment.
We integrate along nearby parallel segments first and pass to the limit.
-/

public section

open Filter Topology MeasureTheory Metric Set

namespace LipschitzOnWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} {K : NNReal} {x u : E} {a b c : ℝ}

/-- Almost all points on almost every translate of a line are regular where the
Lipschitz hypothesis holds in a neighborhood. -/
theorem dense_regular_lines (hf : LipschitzOnWith K f s) (u : E) :
    Dense {y : E | ∀ᵐ t : ℝ, y + t • u ∈ interior s → DifferentiableAt ℝ f (y + t • u)} := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let L : ℝ →ₗ[ℝ] E := LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) u
  have h : ∀ᵐ y ∂μ, y ∈ interior s → DifferentiableAt ℝ f y := by
    filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hys
    exact (hy (interior_subset hys)).differentiableAt (mem_interior_iff_mem_nhds.mp hys)
  obtain ⟨N, hn, hmeas, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hc : ∀ᵐ y ∂μ, y ∈ Nᶜ := by simpa [ae_iff]
  apply Measure.dense_of_ae (μ := μ)
  filter_upwards [(ae_ae_add_linearMap_mem_iff L volume μ hmeas.compl).2 hc] with y hy
  filter_upwards [hy] with t ht
  exact of_not_not (fun hbad => ht (hn hbad))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem eval_sub_le_of_regular (hf : LipschitzOnWith K f s) (L : F →L[ℝ] ℝ)
    (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, x + t • u ∈ interior s ∧
      (DifferentiableAt ℝ f (x + t • u) → L (fderiv ℝ f (x + t • u) u) ≤ c))
    (hr : ∀ᵐ t : ℝ, x + t • u ∈ interior s → DifferentiableAt ℝ f (x + t • u)) :
    L (f (x + b • u) - f (x + a • u)) ≤ (b - a) * c := by
  let g (t : ℝ) := L (f (x + t • u))
  have ha : AbsolutelyContinuousOnInterval g a b := by
    let D := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u
    have hh := (LipschitzWith.const x).add D.lipschitz
    exact (L.lipschitz.comp_lipschitzOnWith (hf.comp hh.lipschitzOnWith (by
      rw [uIcc_of_le hab]
      intro t ht
      exact interior_subset (hs t ht).1))).absolutelyContinuousOnInterval
  have hb : (fun t => deriv g t) ≤ᵐ[volume.restrict (Icc a b)] fun _ => c := by
    change ∀ᵐ t ∂volume.restrict (Icc a b), deriv g t ≤ c
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hr] with t ht ht'
    obtain ⟨hmem, hle⟩ := hs t ht'
    have hd := ht hmem
    have hline : HasDerivAt (fun q : ℝ => x + q • u) u t := by
      simpa using (((hasDerivAt_id' t).smul_const u).const_add x)
    have hder : HasDerivAt g (L (fderiv ℝ f (x + t • u) u)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hline)
    rw [hder.deriv]
    exact hle hd
  have hi := intervalIntegral.integral_mono_ae_restrict hab ha.intervalIntegrable_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ => c) volume a b) hb
  rw [ha.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [map_sub]
  exact hi

/-- A uniform scalar upper bound on regular derivatives near a closed segment
bounds the increment of a scalarization along that segment. -/
theorem eval_segment_le (hf : LipschitzOnWith K f s) (L : F →L[ℝ] ℝ)
    (hab : a ≤ b) (hmem : ∀ t ∈ Icc a b, x + t • u ∈ interior s)
    (hd : ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 (x + t • u),
      DifferentiableAt ℝ f z → L (fderiv ℝ f z u) ≤ c) :
    L (f (x + b • u) - f (x + a • u)) ≤ (b - a) * c := by
  let V := interior s ∩ interior {z | DifferentiableAt ℝ f z → L (fderiv ℝ f z u) ≤ c}
  let g (p : E × ℝ) := p.1 + p.2 • u
  have ho : IsOpen (g ⁻¹' V) :=
    (isOpen_interior.inter isOpen_interior).preimage (by unfold g; fun_prop)
  have hs : {x} ×ˢ Icc a b ⊆ g ⁻¹' V := by
    rintro ⟨y, t⟩ ⟨(rfl : y = x), ht⟩
    exact ⟨hmem t ht, mem_interior_iff_mem_nhds.mpr (hd t ht)⟩
  obtain ⟨U, W, hu, _, hx, hw, hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  have hr := mem_closure_iff_frequently.mp (hf.dense_regular_lines u x)
  have hcont (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt (fun y => f (y + t • u)) x :=
    (hf.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp (hmem t ht))).tendsto.comp
      (show Tendsto (fun y => y + t • u) (𝓝 x) (𝓝 (x + t • u)) from
        tendsto_id.add tendsto_const_nhds)
  have he := (L.continuous.continuousAt.comp
    ((hcont b (right_mem_Icc.mpr hab)).sub (hcont a (left_mem_Icc.mpr hab)))).tendsto
  apply isClosed_Iic.mem_of_frequently_of_tendsto _ he
  refine (hr.and_eventually (hu.mem_nhds (hx (mem_singleton x)))).mono ?_
  rintro y ⟨hy, hyU⟩
  refine hf.eval_sub_le_of_regular L hab ?_ hy
  intro t ht
  have hv : y + t • u ∈ V := hsub (show (y, t) ∈ U ×ˢ W from ⟨hyU, hw ht⟩)
  exact ⟨hv.1, interior_subset hv.2⟩

/-- A linearization estimate on a ray. Only regular derivatives in neighborhoods
of positive times are needed. No differentiability is required on the ray itself. -/
theorem norm_sub_segment_le (hf : LipschitzOnWith K f s)
    {w : F} (hb : 0 < b) (hc : 0 ≤ c)
    (hmem : ∀ t ∈ Icc 0 b, x + t • u ∈ interior s)
    (hd : ∀ t ∈ Ioc 0 b, ∀ᶠ z in 𝓝 (x + t • u),
      DifferentiableAt ℝ f z → ‖fderiv ℝ f z u - w‖ ≤ c) :
    ‖f (x + b • u) - f x - b • w‖ ≤ b * c := by
  by_cases hz : ‖f (x + b • u) - f x - b • w‖ = 0
  · exact hz.le.trans (mul_nonneg hb.le hc)
  obtain ⟨L, hL, he⟩ := exists_dual_vector ℝ _ hz
  have hL' (v : F) : L v ≤ ‖v‖ :=
    (le_abs_self _).trans (by simpa [hL] using L.le_opNorm v)
  have h (a : ℝ) (ha : a ∈ Ioc 0 b) :
      L (f (x + b • u) - f (x + a • u)) ≤ (b - a) * (c + L w) := by
    apply hf.eval_segment_le L ha.2
    · exact fun t ht => hmem t ⟨ha.1.le.trans ht.1, ht.2⟩
    intro t ht
    filter_upwards [hd t ⟨ha.1.trans_le ht.1, ht.2⟩] with z hz' hreg
    exact sub_le_iff_le_add.mp (by
      rw [← map_sub]
      exact (hL' _).trans (hz' hreg))
  have hx : x ∈ interior s := by simpa using hmem 0 (left_mem_Icc.mpr hb.le)
  have ht0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hline : Tendsto (fun a : ℝ => x + a • u) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (ht0.smul
        (tendsto_const_nhds (x := u)))
  have ht := (hf.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hx)).tendsto.comp hline
  have hi : L (f (x + b • u) - f x) ≤ (b - 0) * (c + L w) :=
    le_of_tendsto_of_tendsto (L.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ht))
      ((tendsto_const_nhds.sub ht0).mul tendsto_const_nhds)
      (by filter_upwards [Ioc_mem_nhdsGT hb] with a ha using h a ha)
  change L _ = ‖f (x + b • u) - f x - b • w‖ at he
  rw [← he, map_sub, map_smul, smul_eq_mul]
  linarith

end LipschitzOnWith
