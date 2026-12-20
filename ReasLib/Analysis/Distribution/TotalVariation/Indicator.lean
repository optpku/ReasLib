/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Geometry.Euclidean.C2Boundary.Flux
public import ReasLib.Analysis.Distribution.TotalVariation
public import ReasLib.Algebra.Order.Ring.Abs
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Indicator data and boundary variation

The indicator divergence pairing is the outward flux scaled by the amplitude.
Localized normal fields and surface area give lower and upper variation bounds.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace VariationalRegularization

namespace HasC2BoundaryIn

/-- A `C¹` compactly supported ambient field whose
topological support lies in `Ω` packages as an admissible test field once it
satisfies the pointwise norm bound. -/
private lemma contDiffFieldToAdmissibleTestField
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hψ_cont : ContDiff ℝ 1 ψ)
    (hψ_compact : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hψ_norm : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψ x‖ ≤ 1) :
    ∃ v : AdmissibleTestField Ω, ∀ x, v.toTestFunction x = ψ x := by
  -- Package the ambient `C¹` field into the admissible owner.
  refine ⟨AdmissibleTestField.ofTestFunction
      (TestFunction.mk ψ hψ_cont hψ_compact hψ_subset) ?_, ?_⟩
  · intro x hx
    simpa using hψ_norm x hx
  · intro x
    rfl

end HasC2BoundaryIn

/-- On the boundary, the inner product of an admissible field and a unit normal
has norm at most `1`. -/
private lemma boundaryInner_norm_le_one
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_frontier_subset : frontier E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hn_unit : ∀ x ∈ frontier E, ‖n x‖ = 1)
    (v : AdmissibleTestField Ω)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier E) :
    ‖inner ℝ (v.toTestFunction x) (n x)‖ ≤ 1 := by
  have hv : ‖v.toTestFunction x‖ ≤ 1 := v.norm_le_one x (h_frontier_subset hx)
  have hn : ‖n x‖ ≤ 1 := by simp [hn_unit x hx]
  calc
    ‖inner ℝ (v.toTestFunction x) (n x)‖ ≤ ‖v.toTestFunction x‖ * ‖n x‖ :=
      norm_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul hv hn (norm_nonneg _) (by positivity)
    _ = 1 := by ring

/-- If `n` has unit norm on `frontier E` and an admissible field agrees there with
`Real.sign f₀ • n`, then their inner product is the constant `Real.sign f₀` on the frontier. -/
lemma boundaryInner_eq_sign_of_normalExtension
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {f₀ : ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hn_unit : ∀ x ∈ frontier E, ‖n x‖ = 1)
    (v : AdmissibleTestField Ω)
    (h_normal_extension :
      ∀ x ∈ frontier E, v.toTestFunction x = Real.sign f₀ • n x)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier E) :
    inner ℝ (v.toTestFunction x) (n x) = Real.sign f₀ := by
  rw [h_normal_extension x hx, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_unit x hx]
  norm_num

namespace HasC2BoundaryIn

/-- For a regular C² boundary and a measurable indicator set of finite domain measure,
the admissible divergence pairing is the outward flux scaled by f₀. -/
theorem boundary_pairing
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {f₀ : ℝ}
    {hE_meas : MeasurableSet E}
    {hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤}
    (v : AdmissibleTestField Ω) :
    admissibleDivergencePairing
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v =
      f₀ *
        ∫ x in frontier E,
          inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x)
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
  obtain ⟨hv_cont, hv_compact, hv_subset, _hv_norm⟩ := v.spec
  have hindicator :
      (fun x =>
          MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀ x *
            admissibleDivergence v x) =ᵐ[domainMeasure Ω]
        fun x => E.indicator (fun y => f₀ * admissibleDivergence v y) x := by
    -- Replace the `Lp` indicator datum by its pointwise indicator representative.
    have hIndicatorConst :
        (fun x => MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀ x) =ᵐ[domainMeasure Ω]
          E.indicator (fun _ => f₀) := by
      simpa using
        (@MeasureTheory.indicatorConstLp_coeFn
          (EuclideanSpace ℝ (Fin d)) ℝ _ (1 : ENNReal) (domainMeasure Ω) _ E
          hE_meas hE_finite f₀)
    filter_upwards [hIndicatorConst] with x hx
    by_cases hxE : x ∈ E
    · simp [hx, hxE, admissibleDivergence]
    · simp [hx, hxE, admissibleDivergence]
  -- Expand the pairing, rewrite it as a set integral over `E`, and then
  -- hand the geometry to the raw flux theorem above.
  rw [admissibleDivergencePairing_def]
  calc
    ∫ x,
        MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀ x *
          admissibleDivergence v x ∂domainMeasure Ω
        =
          ∫ x, E.indicator (fun y => f₀ * admissibleDivergence v y) x ∂domainMeasure Ω := by
            exact MeasureTheory.integral_congr_ae hindicator
    _ = ∫ x in E, f₀ * admissibleDivergence v x ∂domainMeasure Ω := by
          simpa using
            (MeasureTheory.integral_indicator
              (μ := domainMeasure Ω)
              (f := fun y => f₀ * admissibleDivergence v y)
              hE_meas)
    _ = f₀ * ∫ x in E, admissibleDivergence v x ∂domainMeasure Ω := by
          rw [MeasureTheory.integral_const_mul]
    _ =
        f₀ *
          ∫ x in frontier E,
            inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x)
              ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
          congr 1
          -- The remaining proof obligation is exactly the raw ambient-field flux identity.
          simpa [admissibleDivergence_def] using
            h_boundary.divergence_integral_eq_boundaryFlux
              v.toTestFunction hv_cont hv_compact hv_subset

/-- A cutoff equal to one on a compact frontier core gives an admissible field whose
indicator pairing is the cutoff integral over the frontier scaled by |f₀|. -/
theorem existsLocalizedSignedNormalAdmissible
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {f₀ : ℝ}
    {hE_meas : MeasurableSet E}
    {hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ, ∃ v : AdmissibleTestField Ω,
      Continuous χ ∧
      HasCompactSupport χ ∧
      Set.EqOn χ 1 K ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      admissibleDivergencePairing
          (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v =
        |f₀| *
          ∫ x in frontier E, χ x
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
  obtain ⟨χ, U, hU_open, hχ_cont, hχ_compact, hχ_subsetU, hU_subset, hχ_one, hχ_range, hU_grad⟩ :=
    h_boundary.existsFrontierCutoffWithRegularSupport hK_compact hK_subset
  let ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    ((‖gradient h_boundary.boundary.definingFunction x‖)⁻¹ : ℝ) •
      gradient h_boundary.boundary.definingFunction x
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    (fun x ↦ Real.sign f₀ * χ x) • ν
  have hν_cont : ContDiffOn ℝ 1 ν U := by
    -- The normalized gradient is `C¹` on the regular neighborhood carrying the cutoff support.
    simpa [ν] using
      contDiffOn_normalizedGradient h_boundary hU_open hU_subset hU_grad
  have hψ_cont : ContDiff ℝ 1 ψ := by
    -- The witness field is smooth on `U`, and outside `U` it vanishes near each point because
    -- the cutoff support stays inside `U`.
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have hχx : ContDiffAt ℝ 1 χ x := hχ_cont.contDiffAt
      have hνx : ContDiffAt ℝ 1 ν x := hν_cont.contDiffAt (hU_open.mem_nhds hxU)
      simpa [ψ] using ((contDiffAt_const.mul hχx).smul hνx)
    · have hxχ : x ∉ tsupport χ := by
        exact fun hxχ ↦ hxU (hχ_subsetU hxχ)
      have hχ_zero : χ =ᶠ[nhds x] 0 := by
        rwa [notMem_tsupport_iff_eventuallyEq] at hxχ
      have hψ_zero : ψ =ᶠ[nhds x] (fun _ ↦ 0) := by
        filter_upwards [hχ_zero] with y hy
        simp [ψ, hy]
      simpa using
        (ContDiffAt.congr_of_eventuallyEq
          (x := x) (f := fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (f₁ := ψ)
          (contDiffAt_const : ContDiffAt ℝ 1 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) x)
          hψ_zero)
  have hscalar_compact : HasCompactSupport (fun x ↦ Real.sign f₀ * χ x) := by
    simpa [Pi.mul_def, mul_comm] using
      (HasCompactSupport.mul_right
        (f := χ) (f' := fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.sign f₀) hχ_compact)
  have hψ_compact : HasCompactSupport ψ := by
    simpa [ψ] using hscalar_compact.smul_right (f' := ν)
  have hscalar_tsupport :
      tsupport (fun x ↦ Real.sign f₀ * χ x) ⊆ tsupport χ := by
    simpa [Pi.mul_def, mul_comm] using
      (tsupport_mul_subset_left
        (f := χ) (g := fun _ : EuclideanSpace ℝ (Fin d) ↦ Real.sign f₀))
  have hψ_subset :
      tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    exact
      (tsupport_smul_subset_left (fun x ↦ Real.sign f₀ * χ x) ν).trans
        (hscalar_tsupport.trans (hχ_subsetU.trans hU_subset))
  have hψ_norm :
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψ x‖ ≤ 1 := by
    intro x _hxΩ
    by_cases hxχ : x ∈ tsupport χ
    · have hxU : x ∈ U := hχ_subsetU hxχ
      have hsign_le : |Real.sign f₀| ≤ 1 := by
        rcases lt_trichotomy f₀ 0 with hf₀ | rfl | hf₀
        · simp [Real.sign_of_neg hf₀]
        · simp
        · simp [Real.sign_of_pos hf₀]
      have hχ_nonneg : 0 ≤ χ x := (hχ_range x).1
      have hχ_le : χ x ≤ 1 := (hχ_range x).2
      rw [show ψ x = (Real.sign f₀ * χ x) • ν x by rfl, norm_smul, Real.norm_eq_abs,
        show ‖ν x‖ = 1 by
          simpa [ν] using norm_smul_inv_norm (𝕜 := ℝ) (hU_grad x hxU), mul_one]
      rw [abs_mul, abs_of_nonneg hχ_nonneg]
      exact
        (mul_le_mul hsign_le hχ_le hχ_nonneg (by norm_num : (0 : ℝ) ≤ 1)).trans <| by
          norm_num
    · simp [ψ, image_eq_zero_of_notMem_tsupport hxχ]
  obtain ⟨v, hv_eq⟩ :=
    contDiffFieldToAdmissibleTestField ψ hψ_cont hψ_compact hψ_subset hψ_norm
  refine ⟨χ, v, hχ_cont.continuous, hχ_compact, hχ_one, hχ_range, ?_⟩
  have hv_pairing :=
    h_boundary.boundary_pairing (f₀ := f₀) (hE_meas := hE_meas) (hE_finite := hE_finite) v
  calc
    admissibleDivergencePairing
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v
      =
        f₀ *
          ∫ x in frontier E,
            inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x)
              ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
          simpa using hv_pairing
    _ =
        f₀ *
          ∫ x in frontier E,
            Real.sign f₀ * χ x
              ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
          congr 1
          refine MeasureTheory.setIntegral_congr_fun isClosed_frontier.measurableSet ?_
          intro x hx
          have hvx :
              v.toTestFunction x =
                (Real.sign f₀ * χ x) • h_boundary.outwardNormal x := by
            calc
              v.toTestFunction x = ψ x := hv_eq x
              _ = (Real.sign f₀ * χ x) • ν x := by rfl
              _ = (Real.sign f₀ * χ x) • h_boundary.outwardNormal x := by
                simpa [ν] using congrArg
                  (fun z ↦ (Real.sign f₀ * χ x) • z)
                  (normalizedGradient_eq_outwardNormal_onFrontier h_boundary hx)
          calc
            inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x)
              = inner ℝ ((Real.sign f₀ * χ x) • h_boundary.outwardNormal x)
                  (h_boundary.outwardNormal x) := by simpa [hvx]
            _ = Real.sign f₀ * χ x := by
              rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
                h_boundary.isOutwardNormal.norm_eq_one x hx]
              ring
    _ = (f₀ * Real.sign f₀) *
          ∫ x in frontier E, χ x
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
          rw [MeasureTheory.integral_const_mul, mul_assoc]
    _ = |f₀| *
          ∫ x in frontier E, χ x
            ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) := by
          have hsign : f₀ * Real.sign f₀ = |f₀| := by
            simpa using Real.sub_mul_sign_eq_abs_sub f₀ 0
          rw [hsign]

end HasC2BoundaryIn

/-- If `frontier E ∩ tsupport χ` has finite
codimension-`1` Hausdorff measure, then a cutoff equal to `1` on `K` controls
the Hausdorff mass of `K` by its frontier integral. -/
private theorem frontierCutoffMeasure_le_surfaceIntegral_of_supportMeasure_ne_top
    {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ_cont : Continuous χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_one : Set.EqOn χ 1 K)
    (hχ_range : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hfrontierSupport_ne_top :
      (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
        (frontier E ∩ tsupport χ) ≠ ⊤) :
    ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) K : EReal) ≤
      (((∫ x in frontier E, χ x
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) : ℝ)) : EReal) := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  have htsupport_meas : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hfrontierSupport_meas : MeasurableSet (frontier E ∩ tsupport χ) :=
    isClosed_frontier.measurableSet.inter htsupport_meas
  have hμ_restrict_tsupport_ne_top :
      (μ.restrict (frontier E)) (tsupport χ) ≠ ⊤ := by
    -- Restricting to the frontier turns the support-mass hypothesis into a finite-measure
    -- statement on the compact support itself.
    simpa [μ, MeasureTheory.Measure.restrict_apply, htsupport_meas, Set.inter_comm] using
      hfrontierSupport_ne_top
  have hχ_nonneg : 0 ≤ᵐ[μ.restrict (frontier E)] χ := by
    -- The cutoff range hypothesis gives the nonnegativity needed for all frontier integrals.
    exact Filter.Eventually.of_forall (fun x ↦ (hχ_range x).1)
  have hχ_integrable_on_support :
      MeasureTheory.IntegrableOn χ (tsupport χ) (μ.restrict (frontier E)) := by
    -- Once the frontier-restricted support has finite measure, continuity on the compact support
    -- gives integrability there.
    exact hχ_cont.continuousOn.integrableOn_of_subset_isCompact
      hχ_compact htsupport_meas subset_rfl hμ_restrict_tsupport_ne_top
  have hχ_integrable_frontier :
      MeasureTheory.IntegrableOn χ (frontier E) μ := by
    -- Because `χ` vanishes outside its support, integrability on the support upgrades to the whole
    -- frontier after restricting the ambient measure.
    have hχ_integrable_restrict : MeasureTheory.Integrable (μ := μ.restrict (frontier E)) χ := by
      exact
        (MeasureTheory.integrableOn_iff_integrable_of_support_subset (subset_tsupport χ)).mp
          hχ_integrable_on_support
    simpa [MeasureTheory.IntegrableOn] using hχ_integrable_restrict
  have hK_subset_tsupport : K ⊆ tsupport χ := by
    -- On `K` the cutoff takes the nonzero value `1`, so `K` lies inside the topological support.
    intro x hx
    refine subset_tsupport χ ?_
    simpa [Function.mem_support, hχ_one hx]
  have hK_subset_frontierSupport : K ⊆ frontier E ∩ tsupport χ := by
    intro x hx
    exact ⟨hK_subset hx, hK_subset_tsupport hx⟩
  have hμK_ne_top : μ K ≠ ⊤ := by
    -- The compact piece inherits finite measure from the finite support-localized frontier patch.
    exact MeasureTheory.measure_ne_top_of_subset hK_subset_frontierSupport hfrontierSupport_ne_top
  have hχK_eq_one :
      ∫ x in K, χ x ∂μ = ∫ x in K, (1 : ℝ) ∂μ := by
    -- On the compact piece, the cutoff is exactly `1`.
    refine MeasureTheory.setIntegral_congr_fun hK_compact.isClosed.measurableSet ?_
    intro x hx
    exact hχ_one hx
  have hχ_mono :
      ∫ x in K, χ x ∂μ ≤ ∫ x in frontier E, χ x ∂μ := by
    -- Enlarge the integration set from `K` to `frontier E` using `χ ≥ 0`.
    exact MeasureTheory.setIntegral_mono_set
      (μ := μ)
      (s := K)
      (t := frontier E)
      hχ_integrable_frontier
      hχ_nonneg
      (Filter.Eventually.of_forall hK_subset)
  have hfrontier_nonneg : 0 ≤ ∫ x in frontier E, χ x ∂μ := by
    -- The frontier integral stays nonnegative because the cutoff itself is nonnegative there.
    simpa using MeasureTheory.integral_nonneg_of_ae (μ := μ.restrict (frontier E)) hχ_nonneg
  have hμ_le :
      μ K ≤ ENNReal.ofReal (∫ x in frontier E, χ x ∂μ) := by
    -- Rewrite the compact mass as `∫_K 1`, replace `1` by `χ` on `K`, and then
    -- compare the two set integrals by monotonicity.
    calc
      μ K = ENNReal.ofReal (∫ x in K, (1 : ℝ) ∂μ) := by
        symm
        exact MeasureTheory.ofReal_setIntegral_one_of_measure_ne_top hμK_ne_top
      _ = ENNReal.ofReal (∫ x in K, χ x ∂μ) := by
        rw [hχK_eq_one]
      _ ≤ ENNReal.ofReal (∫ x in frontier E, χ x ∂μ) := by
        exact ENNReal.ofReal_le_ofReal hχ_mono
  have hμ_le_real :
      (μ K).toReal ≤ ∫ x in frontier E, χ x ∂μ := by
    -- Move the ENNReal estimate back to real numbers, where the theorem statement lives.
    simpa [ENNReal.toReal_ofReal hfrontier_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
  -- Convert the ENNReal comparison back to the `EReal` statement used by the
  calc
    (μ K : EReal) = ((μ K).toReal : EReal) := by
      exact (EReal.coe_ennreal_toReal hμK_ne_top).symm
    _ ≤ ((∫ x in frontier E, χ x ∂μ : ℝ) : EReal) := by
      exact_mod_cast hμ_le_real

/-- A `C²` boundary has finite codimension-`1`
Hausdorff mass on each compactly supported frontier patch. -/
private lemma frontierSupportSurfaceMeasure_ne_top
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ_compact : HasCompactSupport χ) :
    (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
      (frontier E ∩ tsupport χ) ≠ ⊤ := by
  have hK_compact : IsCompact (frontier E ∩ tsupport χ) := by
    -- The support-localized frontier piece is compact because `χ` has compact support.
    simpa [Set.inter_comm] using hχ_compact.isCompact.inter_right isClosed_frontier
  exact h_boundary.compactFrontierSurfaceMeasure_ne_top hK_compact fun x hx => hx.1

namespace HasC2BoundaryIn

/-- A continuous compactly supported cutoff valued in [0, 1] and equal to one on a compact
frontier core bounds its surface mass by the integral of the cutoff over the frontier. -/
theorem frontierCutoffMeasure_le_surfaceIntegral
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ_cont : Continuous χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_one : Set.EqOn χ 1 K)
    (hχ_range : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) K : EReal) ≤
      (((∫ x in frontier E, χ x
          ∂(MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)) : ℝ)) : EReal) := by
  have hfrontierSupport_ne_top :
      (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
        (frontier E ∩ tsupport χ) ≠ ⊤ := by
    exact frontierSupportSurfaceMeasure_ne_top h_boundary hχ_compact
  exact frontierCutoffMeasure_le_surfaceIntegral_of_supportMeasure_ne_top
    (K := K) hK_compact hK_subset hχ_cont hχ_compact hχ_one hχ_range
    hfrontierSupport_ne_top

/-- For a measurable set `E` of finite domain measure with a regular `C²` boundary,
the total variation of the indicator with amplitude `f₀` is at least `|f₀|` times the
normalized codimension-one Hausdorff measure of any compact subset `K` of `frontier E`. -/
theorem compactFrontierMeasure_le_totalVariationIndicatorConst
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (h_boundary : HasC2BoundaryIn Ω E)
    {f₀ : ℝ}
    {hE_meas : MeasurableSet E}
    {hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ frontier E) :
    ((|f₀| : ℝ) : EReal) *
        ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
          K : EReal) ≤
      VariationalRegularization.totalVariation
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) := by
  cases d with
  | zero =>
      have hfrontier : frontier E = ∅ := HasC2BoundaryIn.frontier_eq_empty_of_zeroDim h_boundary
      have hK_empty : K = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa [hfrontier] using hK_subset hx
      -- Once the frontier vanishes, every compact frontier piece is empty and the lower bound is trivial.
      simpa [hK_empty] using
        VariationalRegularization.totalVariation_nonneg
          (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀)
  | succ n =>
      let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
        MeasureTheory.Measure.euclideanHausdorffMeasure n
      obtain ⟨χ, v, hχ_cont, hχ_compact, hχ_one, hχ_range, hv_pairing⟩ :=
        h_boundary.existsLocalizedSignedNormalAdmissible
          (f₀ := f₀) (hE_meas := hE_meas) (hE_finite := hE_finite)
          hK_compact hK_subset
      have hμ_le :
          (μ K : EReal) ≤
            (((∫ x in frontier E, χ x ∂μ : ℝ)) : EReal) := by
        -- The compact theorem now factors the geometric lower bound through a single
        -- frontier-cutoff comparison lemma.
        simpa [μ] using
          h_boundary.frontierCutoffMeasure_le_surfaceIntegral
            (K := K) hK_compact hK_subset hχ_cont hχ_compact hχ_one hχ_range
      have hpair_le :
          (((|f₀| * ∫ x in frontier E, χ x ∂μ : ℝ)) : EReal) ≤
            VariationalRegularization.totalVariation
              (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) := by
        -- The localized signed-normal witness attains the cutoff surface integral in the pairing.
        have hv_pairing' :
            (((|f₀| * ∫ x in frontier E, χ x ∂μ : ℝ)) : EReal) =
              (admissibleDivergencePairing
                (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v : EReal) := by
          simpa [μ] using congrArg (fun t : ℝ ↦ (t : EReal)) hv_pairing.symm
        rw [hv_pairing']
        exact admissibleDivergencePairing_le_totalVariation
          (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v
      have habs_nonneg : 0 ≤ ((|f₀| : ℝ) : EReal) := by
        exact_mod_cast abs_nonneg f₀
      have hmul_le :
          ((|f₀| : ℝ) : EReal) * (μ K : EReal) ≤
            ((|f₀| : ℝ) : EReal) *
              ((((∫ x in frontier E, χ x ∂μ : ℝ)) : EReal)) := by
        exact mul_le_mul_of_nonneg_left hμ_le habs_nonneg
      calc
        ((|f₀| : ℝ) : EReal) * (μ K : EReal)
            ≤ ((|f₀| : ℝ) : EReal) *
                ((((∫ x in frontier E, χ x ∂μ : ℝ)) : EReal)) := hmul_le
        _ = (((|f₀| * ∫ x in frontier E, χ x ∂μ : ℝ)) : EReal) := by
          rw [← EReal.coe_mul]
        _ ≤ VariationalRegularization.totalVariation
              (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) := hpair_le

end HasC2BoundaryIn

/-- For a regular C² boundary and a measurable indicator set of finite domain measure,
each admissible pairing is bounded by |f₀| times the frontier surface area. -/
theorem indicatorConst_pairing_le_surfaceArea
    {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {E : Set (EuclideanSpace ℝ (Fin d))}
    {f₀ : ℝ}
    (h_boundary : HasC2BoundaryIn Ω E)
    (hE_meas : MeasurableSet E)
    (hE_finite : VariationalRegularization.domainMeasure Ω E ≠ ⊤)
    (v : AdmissibleTestField Ω) :
    (admissibleDivergencePairing
        (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v : EReal) ≤
      ((|f₀| : ℝ) : EReal) *
        ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))
          (frontier E) : EReal) := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  by_cases hμtop : μ (frontier E) = ⊤
  · by_cases hf₀ : f₀ = 0
    · subst f₀
      rw [h_boundary.boundary_pairing v]
      simp
    · have hrhs :
        ((|f₀| : ℝ) : EReal) * (μ (frontier E) : EReal) = ⊤ := by
        rw [hμtop]
        simpa using EReal.coe_mul_top_of_pos (abs_pos.mpr hf₀)
      rw [hrhs]
      exact le_top
  · have hIntAbs :
      |∫ x in frontier E, inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x) ∂μ|
        ≤ 1 * μ.real (frontier E) := by
      simpa [Real.norm_eq_abs] using
        (MeasureTheory.norm_setIntegral_le_of_norm_le_const
          (lt_top_iff_ne_top.mpr hμtop)
          (fun x hx ↦ boundaryInner_norm_le_one
            h_boundary.frontier_subset h_boundary.outwardNormal
            h_boundary.isOutwardNormal.norm_eq_one v hx))
    have hreal :
        admissibleDivergencePairing
            (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v
          ≤ |f₀| * μ.real (frontier E) := by
      calc
        admissibleDivergencePairing
            (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v
            = f₀ *
                ∫ x in frontier E,
                  inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x) ∂μ := by
                    simpa [μ] using h_boundary.boundary_pairing v
        _ ≤ |f₀| *
              |∫ x in frontier E,
                  inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x) ∂μ| := by
          have hpair_abs :
              |f₀ * ∫ x in frontier E,
                  inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x) ∂μ|
                ≤ |f₀| *
                    |∫ x in frontier E,
                        inner ℝ (v.toTestFunction x) (h_boundary.outwardNormal x) ∂μ| := by
            rw [abs_mul]
          exact (le_abs_self _).trans hpair_abs
        _ ≤ |f₀| * (1 * μ.real (frontier E)) := by
          exact mul_le_mul_of_nonneg_left hIntAbs (abs_nonneg f₀)
        _ = |f₀| * μ.real (frontier E) := by ring
    have hmeasure_cast :
        ((μ.real (frontier E) : ℝ) : EReal) = (μ (frontier E) : EReal) := by
      have hcoe_toReal :
          (((μ (frontier E) : EReal).toReal : ℝ) : EReal) = (μ (frontier E) : EReal) :=
        EReal.coe_toReal (by simpa using hμtop) (by simp)
      simpa [MeasureTheory.Measure.real, μ] using
        hcoe_toReal
    have hreal_cast :
        (admissibleDivergencePairing
            (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v : EReal)
          ≤ ((|f₀| * μ.real (frontier E) : ℝ) : EReal) := by
      exact_mod_cast hreal
    calc
      (admissibleDivergencePairing
          (MeasureTheory.indicatorConstLp 1 hE_meas hE_finite f₀) v : EReal)
          ≤ ((|f₀| * μ.real (frontier E) : ℝ) : EReal) := hreal_cast
      _ = ((|f₀| : ℝ) : EReal) * ((μ.real (frontier E) : ℝ) : EReal) := by
        rw [← EReal.coe_mul]
      _ = ((|f₀| : ℝ) : EReal) * (μ (frontier E) : EReal) := by
        rw [hmeasure_cast]

end VariationalRegularization
