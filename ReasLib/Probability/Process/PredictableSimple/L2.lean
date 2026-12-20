/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PredictableSimple
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The L² closure of predictable simple processes

Square-integrable predictable simple processes are realized in `L²(μ ⊗ dt)`
on the sample space and nonnegative time, and their classes form a submodule.
Under a probability measure, the squared pseudonorm of a step representation
sums the expected squared coefficients weighted by their interval lengths.
The simple classes are dense in the closure, and deterministic time truncation
acts on that closure as a continuous linear contraction.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The product measure `μ ⊗ dt` on `Ω × [0, ∞)` used for the `L²` theory of processes. -/
noncomputable abbrev processMeasure (μ : Measure Ω) : Measure (Ω × ℝ) :=
  μ.prod ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ)))

/-- Regard a nonnegative-time process as a function on `Ω × ℝ`, with negative times clamped to
`0`. On `processMeasure μ`, this agrees almost everywhere with the usual restriction to
`Ω × [0, ∞)`. -/
abbrev processToTimeSpaceFun (H : NNReal → Ω → ℝ) : Ω × ℝ → ℝ :=
  Function.uncurry fun ω (t : ℝ) ↦ H t.toNNReal ω

/-- The canonical `L²(μ ⊗ dt)` image of the globally square-integrable predictable simple
processes. -/
def predictableSimpleProcessL2 (ℱ : Filtration NNReal mΩ) (μ : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 (processMeasure μ)) where
  carrier := {f | ∃ H : PredictableSimpleProcess ℱ,
    ∃ hH : MemLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)) (2 : ℝ≥0∞) (processMeasure μ),
      f = hH.toLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ))}
  zero_mem' := by
    have h0 : MemLp (processToTimeSpaceFun ((0 : PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ))
        (2 : ℝ≥0∞) (processMeasure μ) := by
      change MemLp (0 : Ω × ℝ → ℝ) (2 : ℝ≥0∞) (processMeasure μ)
      exact (MemLp.zero : MemLp (0 : Ω × ℝ → ℝ) (2 : ℝ≥0∞) (processMeasure μ))
    refine ⟨0, h0, ?_⟩
    exact (MemLp.toLp_zero h0).symm
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨H, hH, rfl⟩
    rcases hg with ⟨G, hG, rfl⟩
    have heq : processToTimeSpaceFun ((H + G : PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ) =
        processToTimeSpaceFun H + processToTimeSpaceFun G := by
      funext p
      rfl
    refine ⟨H + G, ?_⟩
    rw [heq]
    exact ⟨hH.add hG, (MemLp.toLp_add hH hG).symm⟩
  smul_mem' := by
    intro a f hf
    rcases hf with ⟨H, hH, rfl⟩
    have heq : processToTimeSpaceFun ((a • H : PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ) =
        a • processToTimeSpaceFun H := by
      funext p
      rfl
    refine ⟨a • H, ?_⟩
    rw [heq]
    exact ⟨hH.const_smul a, (MemLp.toLp_const_smul a hH).symm⟩

/-- A globally square-integrable predictable simple process defines an element of the canonical
`L²(μ ⊗ dt)` space of predictable simple integrands. -/
theorem toLp_mem_predictableSimpleProcessL2
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (H : PredictableSimpleProcess ℱ)
    (hH : MemLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)) (2 : ℝ≥0∞) (processMeasure μ)) :
    hH.toLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)) ∈ predictableSimpleProcessL2 ℱ μ :=
  ⟨H, hH, rfl⟩

/-- The canonical `L²(μ ⊗ dt)` element represented by a globally square-integrable predictable
simple process. -/
noncomputable def predictableSimpleProcessToL2
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (H : PredictableSimpleProcess ℱ)
    (hH : MemLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)) (2 : ℝ≥0∞) (processMeasure μ)) :
    predictableSimpleProcessL2 ℱ μ :=
  ⟨hH.toLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)),
    toLp_mem_predictableSimpleProcessL2 H hH⟩

/-- Coercing `predictableSimpleProcessToL2 H hH` to the ambient `L²(μ ⊗ dt)` space recovers the
represented `Lp` class. -/
@[simp] theorem predictableSimpleProcessToL2_coe
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (H : PredictableSimpleProcess ℱ)
    (hH : MemLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)) (2 : ℝ≥0∞) (processMeasure μ)) :
    ((predictableSimpleProcessToL2 H hH : predictableSimpleProcessL2 ℱ μ) :
      Lp ℝ 2 (processMeasure μ)) =
      hH.toLp (processToTimeSpaceFun (H : NNReal → Ω → ℝ)) :=
  rfl

/-- The pseudonorm on the vector space of predictable simple processes. -/
noncomputable def predictableSimpleProcessNorm {ℱ : Filtration NNReal mΩ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : PredictableSimpleProcess ℱ) : ℝ :=
  Real.sqrt
    (∫ ω, ∫ t in Set.Ici (0 : ℝ), ((H : NNReal → Ω → ℝ) t.toNNReal ω) ^ 2
      ∂ (MeasureSpace.volume : Measure ℝ) ∂ μ)

/-- The square of the pseudonorm, written directly in the integral form
`E[∫₀^∞ H_s^2 ds]`. -/
noncomputable def predictableSimpleProcessNormSq {ℱ : Filtration NNReal mΩ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : PredictableSimpleProcess ℱ) : ℝ :=
  ∫ ω, ∫ t in Set.Ici (0 : ℝ), ((H : NNReal → Ω → ℝ) t.toNNReal ω) ^ 2
    ∂ (MeasureSpace.volume : Measure ℝ) ∂ μ

/-- Unfolding `predictableSimpleProcessNormSq` gives the defining integral formula on the
underlying process. -/
theorem predictableSimpleProcessNormSq_def {ℱ : Filtration NNReal mΩ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : PredictableSimpleProcess ℱ) :
    predictableSimpleProcessNormSq μ H =
      ∫ ω, ∫ t in Set.Ici (0 : ℝ), ((H : NNReal → Ω → ℝ) t.toNNReal ω) ^ 2
        ∂ (MeasureSpace.volume : Measure ℝ) ∂ μ :=
  rfl

/-- On an active strip, squaring the step process leaves exactly the
corresponding squared coefficient term. -/
private theorem PredictableStepRepresentation.sq_toProcess_eq_indicatorSum_of_mem_interval
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (ω : Ω)
    (i : Fin data.n) {t : ℝ} (ht0 : 0 ≤ t)
    (hti : t.toNNReal ∈ Set.Ioc (data.times i.castSucc) (data.times i.succ)) :
    (data.toProcess t.toNNReal ω) ^ 2 =
      ∑ i,
        (data.coeff i ω) ^ 2 *
          Set.indicator
            (Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ))
            (fun _ : ℝ ↦ (1 : ℝ)) t := by
  have hti_real :
      t ∈ Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ) := by
    exact ⟨Real.lt_toNNReal_iff_coe_lt.mp hti.1, Real.toNNReal_le_iff_le_coe.mp hti.2⟩
  have hproc : data.toProcess t.toNNReal ω = data.coeff i ω :=
    data.toProcess_eq_coeff_of_mem_interval i hti ω
  calc
    (data.toProcess t.toNNReal ω) ^ 2 = (data.coeff i ω) ^ 2 := by rw [hproc]
    _ =
        ∑ j,
          (data.coeff j ω) ^ 2 *
            Set.indicator
              (Set.Ioc ((data.times j.castSucc : NNReal) : ℝ) (data.times j.succ))
              (fun _ : ℝ ↦ (1 : ℝ)) t := by
          symm
          rw [Finset.sum_eq_single i]
          · simp [hti_real]
          · intro j _ hji
            have hj_not :
                t ∉ Set.Ioc ((data.times j.castSucc : NNReal) : ℝ) (data.times j.succ) := by
              intro htj
              have htj_nn :
                  t.toNNReal ∈ Set.Ioc (data.times j.castSucc) (data.times j.succ) := by
                exact ⟨Real.lt_toNNReal_iff_coe_lt.mpr htj.1, Real.toNNReal_le_iff_le_coe.mpr htj.2⟩
              exact data.not_mem_interval_of_ne hji hti htj_nn
            simp [hj_not]
          · simp

/-- Once time is past the last partition point, every strip
indicator vanishes. -/
private theorem PredictableStepRepresentation.sq_toProcess_eq_indicatorSum_of_last_lt
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (ω : Ω) {t : ℝ}
    (ht0 : 0 ≤ t) (hAfter : data.times (Fin.last data.n) < t.toNNReal) :
    (data.toProcess t.toNNReal ω) ^ 2 =
      ∑ i,
        (data.coeff i ω) ^ 2 *
          Set.indicator
            (Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ))
            (fun _ : ℝ ↦ (1 : ℝ)) t := by
  have hAfterReal : (data.times (Fin.last data.n) : ℝ) < t := by
    exact Real.lt_toNNReal_iff_coe_lt.mp hAfter
  have hproc : data.toProcess t.toNNReal ω = 0 := by
    exact data.toProcess_eq_zero_of_last_lt hAfter ω
  calc
    (data.toProcess t.toNNReal ω) ^ 2 = 0 := by simp [hproc]
    _ =
        ∑ j,
          (data.coeff j ω) ^ 2 *
            Set.indicator
              (Set.Ioc ((data.times j.castSucc : NNReal) : ℝ) (data.times j.succ))
              (fun _ : ℝ ↦ (1 : ℝ)) t := by
          symm
          refine Finset.sum_eq_zero ?_
          intro j hj
          have hj_upper :
              ((data.times j.succ : NNReal) : ℝ) ≤ data.times (Fin.last data.n) := by
            exact_mod_cast data.times_strictMono.monotone (Fin.le_last j.succ)
          have hj_not :
              t ∉ Set.Ioc ((data.times j.castSucc : NNReal) : ℝ) (data.times j.succ) := by
            exact fun htj ↦ (not_le_of_gt hAfterReal) (le_trans htj.2 hj_upper)
          simp [hj_not]

/-- At a nonnegative time, squaring the step process produces the
corresponding sum of squared coefficients times strip indicators. -/
private theorem PredictableStepRepresentation.sq_toProcess_eq_indicatorSum_of_nonneg
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (ω : Ω) {t : ℝ}
    (ht0 : 0 ≤ t) :
    (data.toProcess t.toNNReal ω) ^ 2 =
      ∑ i,
        (data.coeff i ω) ^ 2 *
          Set.indicator
            (Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ))
            (fun _ : ℝ ↦ (1 : ℝ)) t := by
  by_cases ht_eq : t = 0
  · subst ht_eq
    simp [PredictableStepRepresentation.toProcess_apply]
  · by_cases ht_le_last : t.toNNReal ≤ data.times (Fin.last data.n)
    · have ht_pos : 0 < t.toNNReal := by
        have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        exact Real.toNNReal_pos.mpr this
      obtain ⟨i, hti⟩ := data.exists_mem_interval_of_pos_le_last ht_pos ht_le_last
      exact data.sq_toProcess_eq_indicatorSum_of_mem_interval ω i ht0 hti
    · exact data.sq_toProcess_eq_indicatorSum_of_last_lt ω ht0 (lt_of_not_ge ht_le_last)

/-- The indicator of a nonnegative strip is integrable on `[0, ∞)`. -/
private theorem integrable_indicator_Ioc_on_Ici
    (a b : NNReal) :
    Integrable
      (Set.indicator (Set.Ioc (a : ℝ) b) (fun _ : ℝ ↦ (1 : ℝ)))
      ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) := by
  have hsubset : Set.Ioc (a : ℝ) b ⊆ Set.Ici (0 : ℝ) := by
    intro t ht
    exact le_of_lt <| lt_of_le_of_lt a.coe_nonneg ht.1
  have hfinite :
      ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) (Set.Ioc (a : ℝ) b) ≠ ∞ := by
    rw [Measure.restrict_apply' measurableSet_Ici, Set.inter_eq_left.2 hsubset]
    exact ne_of_lt measure_Ioc_lt_top
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const hfinite

/-- Integrating a constant multiple of a strip indicator over
`[0, ∞)` returns the interval length. -/
private theorem integral_const_mul_indicator_Ioc_on_Ici
    (a b : NNReal) (c : ℝ) (hab : a ≤ b) :
    ∫ t in Set.Ici (0 : ℝ), c * Set.indicator (Set.Ioc (a : ℝ) b) (fun _ : ℝ ↦ (1 : ℝ)) t =
      c * ((b - a : NNReal) : ℝ) := by
  have hsubset : Set.Ioc (a : ℝ) b ⊆ Set.Ici (0 : ℝ) := by
    intro t ht
    exact le_of_lt <| lt_of_le_of_lt a.coe_nonneg ht.1
  have hlength :
      ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))).real (Set.Ioc (a : ℝ) b) =
        ((b - a : NNReal) : ℝ) := by
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ici, Set.inter_eq_left.2 hsubset,
      Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), NNReal.coe_sub hab]
  rw [integral_const_mul]
  have hindicator :
      ∫ t in Set.Ici (0 : ℝ),
          Set.indicator (Set.Ioc (a : ℝ) b) (fun _ : ℝ ↦ (1 : ℝ)) t ∂ (volume : Measure ℝ) =
        ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))).real (Set.Ioc (a : ℝ) b) := by
    have hindicator' :=
      integral_indicator_one
        (μ := (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))) (s := Set.Ioc (a : ℝ) b)
        measurableSet_Ioc
    simpa using hindicator'
  rw [hindicator, hlength]

/-- For fixed `ω`, integrating the squared step process over time
produces the finite sum of coefficient squares times interval lengths. -/
private theorem PredictableStepRepresentation.timeIntegralSq_eq_sum
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (ω : Ω) :
    ∫ t in Set.Ici (0 : ℝ), (data.toProcess t.toNNReal ω) ^ 2 =
      ∑ i,
        (data.coeff i ω) ^ 2 *
          ((data.times i.succ - data.times i.castSucc : NNReal) : ℝ) := by
  have hpoint :
      (fun t : ℝ ↦ (data.toProcess t.toNNReal ω) ^ 2) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ))]
        fun t ↦
          ∑ i,
            (data.coeff i ω) ^ 2 *
              Set.indicator
                (Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ))
                (fun _ : ℝ ↦ (1 : ℝ)) t := by
    -- Work pointwise on nonnegative times, where `t.toNNReal` agrees with `t`.
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht0
    exact data.sq_toProcess_eq_indicatorSum_of_nonneg ω ht0
  calc
    ∫ t in Set.Ici (0 : ℝ), (data.toProcess t.toNNReal ω) ^ 2 =
        ∫ t in Set.Ici (0 : ℝ),
          ∑ i,
            (data.coeff i ω) ^ 2 *
              Set.indicator
                (Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ))
                (fun _ : ℝ ↦ (1 : ℝ)) t := by
      exact integral_congr_ae hpoint
    _ =
        ∑ i,
          ∫ t in Set.Ici (0 : ℝ),
            (data.coeff i ω) ^ 2 *
              Set.indicator
                (Set.Ioc ((data.times i.castSucc : NNReal) : ℝ) (data.times i.succ))
                (fun _ : ℝ ↦ (1 : ℝ)) t := by
      rw [integral_finsetSum]
      intro i hi
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (integrable_indicator_Ioc_on_Ici (data.times i.castSucc) (data.times i.succ)).const_mul
          ((data.coeff i ω) ^ 2)
    _ =
        ∑ i,
          (data.coeff i ω) ^ 2 *
            ((data.times i.succ - data.times i.castSucc : NNReal) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      -- Each strip contributes its coefficient square times the length of that interval.
      exact integral_const_mul_indicator_Ioc_on_Ici
        (data.times i.castSucc) (data.times i.succ) ((data.coeff i ω) ^ 2)
        (le_of_lt (data.times_strictMono i.castSucc_lt_succ))

-- Proof sketch: integrate the square of the step representation interval by interval. The
-- indicator functions have disjoint supports and contribute exactly the interval lengths
-- `tᵢ₊₁ - tᵢ`, yielding the sum formula.
/-- For a chosen predictable-step representation, the square of the pseudonorm of
the associated predictable simple process agrees with the sum
`∑ E[h_i^2] (t_{i+1} - t_i)`. -/
theorem predictableSimpleProcessNormSq_eq_sum {ℱ : Filtration NNReal mΩ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (data : PredictableStepRepresentation ℱ) :
    predictableSimpleProcessNormSq μ data.toPredictableSimpleProcess =
      ∑ i,
        (∫ ω, (data.coeff i ω) ^ 2 ∂ μ) *
          ((data.times i.succ - data.times i.castSucc : NNReal) : ℝ) := by
  have hCoeffSq_integrable : ∀ i : Fin data.n, Integrable (fun ω ↦ (data.coeff i ω) ^ 2) μ := by
    intro i
    rcases data.coeff_bounded i with ⟨C, hC⟩
    have hmeas : AEStronglyMeasurable (fun ω ↦ (data.coeff i ω) ^ 2) μ := by
      exact (((data.coeff_measurable i).mono (ℱ.le _) le_rfl).pow_const 2).aestronglyMeasurable
    refine Integrable.of_bound hmeas (|C| ^ 2) ?_
    filter_upwards with ω
    have hle : |data.coeff i ω| ≤ |C| := le_trans (hC ω) (le_abs_self C)
    simpa [Real.norm_eq_abs, abs_pow] using sq_le_sq.mpr hle
  calc
    predictableSimpleProcessNormSq μ data.toPredictableSimpleProcess =
        ∫ ω, ∑ i,
          (data.coeff i ω) ^ 2 *
            ((data.times i.succ - data.times i.castSucc : NNReal) : ℝ) ∂ μ := by
      -- Replace the inner time integral by the fixed-`ω` step-function computation.
      simp [predictableSimpleProcessNormSq_def, PredictableStepRepresentation.timeIntegralSq_eq_sum]
    _ =
        ∑ i, ∫ ω, (data.coeff i ω) ^ 2 *
          ((data.times i.succ - data.times i.castSucc : NNReal) : ℝ) ∂ μ := by
      rw [integral_finsetSum]
      intro i hi
      exact (hCoeffSq_integrable i).mul_const _
    _ =
        ∑ i,
          (∫ ω, (data.coeff i ω) ^ 2 ∂ μ) *
            ((data.times i.succ - data.times i.castSucc : NNReal) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [integral_mul_const]

/-- The realized closure `\overline{\mathcal E}` of the canonical
`L²(μ ⊗ dt)` subspace of predictable simple integrands. -/
noncomputable def PredictableSimpleProcessL2Closure (ℱ : Filtration NNReal mΩ) (μ : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 (processMeasure μ)) :=
  Submodule.topologicalClosure (predictableSimpleProcessL2 ℱ μ)

/-- Include the realized simple `L²` submodule into its topological closure. -/
noncomputable def PredictableSimpleProcessL2Closure.ofSimpleL2
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (H : predictableSimpleProcessL2 ℱ μ) :
    PredictableSimpleProcessL2Closure ℱ μ :=
  ⟨H, Submodule.le_topologicalClosure (predictableSimpleProcessL2 ℱ μ) H.2⟩

/-- The inclusion into the closure preserves the ambient `L²` value. -/
@[simp] theorem PredictableSimpleProcessL2Closure.ofSimpleL2_coe
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (H : predictableSimpleProcessL2 ℱ μ) :
    (ofSimpleL2 H : Lp ℝ 2 (processMeasure μ)) = (H : Lp ℝ 2 (processMeasure μ)) :=
  rfl

/-- The image of the realized simple `L²` submodule is dense in its topological closure. -/
theorem PredictableSimpleProcessL2Closure.denseRange_ofSimpleL2
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω) :
    DenseRange (ofSimpleL2 (ℱ := ℱ) (μ := μ)) :=
  (denseRange_inclusion_iff
    (Submodule.le_topologicalClosure (predictableSimpleProcessL2 ℱ μ))).2 subset_rfl

/-- The half-space of time-space pairs whose time coordinate is at most `t`. -/
private def processLpCutoffSet (t : NNReal) : Set (Ω × ℝ) :=
  {x | x.2 ≤ (t : ℝ)}

/-- The half-space of time-space pairs at or before `t` is measurable. -/
private theorem measurableSet_processLpCutoffSet (t : NNReal) :
    MeasurableSet (processLpCutoffSet (Ω := Ω) t) := by
  simpa [processLpCutoffSet] using measurableSet_le measurable_snd measurable_const

omit mΩ in
/-- Realizing the deterministic-time cutoff on `Ω × ℝ` is exactly
multiplication by the indicator of the time half-space. -/
private theorem processToTimeSpaceFun_cutoffBeforeDeterministicTime
    (t : NNReal) (H : NNReal → Ω → ℝ) :
    MeasureTheory.processToTimeSpaceFun (cutoffBeforeDeterministicTime t H) =
      Set.indicator (processLpCutoffSet (Ω := Ω) t) (MeasureTheory.processToTimeSpaceFun H) := by
  funext x
  by_cases hx : x.2 ≤ (t : ℝ)
  · have hx' : x.2.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hx
    rw [Set.indicator_of_mem (by simpa [processLpCutoffSet] using hx)]
    simp [Function.uncurry, MeasureTheory.processToTimeSpaceFun, cutoffBeforeDeterministicTime, hx']
  · have hx' : ¬ x.2.toNNReal ≤ t := by
      intro hx'
      exact hx (Real.toNNReal_le_iff_le_coe.1 hx')
    rw [Set.indicator_of_notMem (by simpa [processLpCutoffSet] using hx)]
    simp [Function.uncurry, MeasureTheory.processToTimeSpaceFun, cutoffBeforeDeterministicTime, hx']

/-- Restricting an ambient `L²(μ ⊗ dt)` representative to times at or before `t` preserves
square integrability. -/
private theorem memLp_processLpCutoffBefore
    (μ : Measure Ω) (t : NNReal)
    (f : Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
    MemLp
      (Set.indicator (processLpCutoffSet (Ω := Ω) t) fun x ↦ f x)
      (2 : ℝ≥0∞) (MeasureTheory.processMeasure μ) :=
  (Lp.memLp f).indicator (measurableSet_processLpCutoffSet (Ω := Ω) t).nullMeasurableSet

/-- The ambient `L²(μ ⊗ dt)` class of the indicator restriction to times at or before `t`. -/
private noncomputable def processLpCutoffBeforeFun
    (μ : Measure Ω) (t : NNReal)
    (f : Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
    Lp ℝ 2 (MeasureTheory.processMeasure μ) :=
  (memLp_processLpCutoffBefore μ t f).toLp
    (Set.indicator (processLpCutoffSet (Ω := Ω) t) fun x ↦ f x)

/-- The ambient deterministic-time cutoff is additive on
`L²(μ ⊗ dt)`. -/
private theorem processLpCutoffBeforeFun_add
    (μ : Measure Ω) (t : NNReal)
    (f g : Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
    processLpCutoffBeforeFun μ t (f + g) =
      processLpCutoffBeforeFun μ t f + processLpCutoffBeforeFun μ t g := by
  rw [processLpCutoffBeforeFun, processLpCutoffBeforeFun, processLpCutoffBeforeFun]
  rw [← MemLp.toLp_add (memLp_processLpCutoffBefore μ t f)
    (memLp_processLpCutoffBefore μ t g)]
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  filter_upwards [Lp.coeFn_add f g] with x hx
  by_cases hxt : x ∈ processLpCutoffSet (Ω := Ω) t
  · simpa [hxt] using hx
  · simp [hxt]

/-- The ambient deterministic-time cutoff commutes with scalar
multiplication. -/
private theorem processLpCutoffBeforeFun_smul
    (μ : Measure Ω) (t : NNReal) (a : ℝ)
    (f : Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
    processLpCutoffBeforeFun μ t (a • f) =
      a • processLpCutoffBeforeFun μ t f := by
  rw [processLpCutoffBeforeFun, processLpCutoffBeforeFun]
  rw [← MemLp.toLp_const_smul a (memLp_processLpCutoffBefore μ t f)]
  apply (MemLp.toLp_eq_toLp_iff _ _).2
  filter_upwards [Lp.coeFn_smul a f] with x hx
  by_cases hxt : x ∈ processLpCutoffSet (Ω := Ω) t
  · simp [hxt, hx]
  · simp [hxt]

/-- The deterministic-time cutoff is a contraction on ambient
`L²(μ ⊗ dt)`. -/
private theorem norm_processLpCutoffBeforeFun_le
    (μ : Measure Ω) (t : NNReal)
    (f : Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
    ‖processLpCutoffBeforeFun μ t f‖ ≤ 1 * ‖f‖ := by
  rw [processLpCutoffBeforeFun, Lp.norm_toLp, Lp.norm_def]
  simpa [one_mul] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le (s := processLpCutoffSet (Ω := Ω) t) (fun x ↦ f x)
      (measurableSet_processLpCutoffSet (Ω := Ω) t).nullMeasurableSet)

/-- The ambient deterministic-time cutoff as a linear map on `L²(μ ⊗ dt)`. -/
private noncomputable def processLpCutoffBeforeLinearMap
    (μ : Measure Ω) (t : NNReal) :
    Lp ℝ 2 (MeasureTheory.processMeasure μ) →ₗ[ℝ]
      Lp ℝ 2 (MeasureTheory.processMeasure μ) where
  toFun := processLpCutoffBeforeFun μ t
  map_add' := processLpCutoffBeforeFun_add μ t
  map_smul' := processLpCutoffBeforeFun_smul μ t

/-- The ambient `L²(μ ⊗ dt)` cutoff operator corresponding to the integrand truncation
`H^(t) = H · 1_[0,t]`. -/
private noncomputable def processLpCutoffBefore (μ : Measure Ω) (t : NNReal) :
    Lp ℝ 2 (MeasureTheory.processMeasure μ) →L[ℝ] Lp ℝ 2 (MeasureTheory.processMeasure μ) :=
  LinearMap.mkContinuous
    (processLpCutoffBeforeLinearMap μ t)
    1
    (norm_processLpCutoffBeforeFun_le μ t)

/-- Coercing the ambient cutoff operator to functions recovers the
indicator cutoff almost everywhere. -/
private theorem processLpCutoffBefore_coeFn
    (μ : Measure Ω) (t : NNReal)
    (f : Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
    ((
        processLpCutoffBefore μ t f :
          Lp ℝ 2 (MeasureTheory.processMeasure μ)
      ) : Ω × ℝ → ℝ) =ᵐ[MeasureTheory.processMeasure μ]
      Set.indicator (processLpCutoffSet (Ω := Ω) t) (fun x ↦ f x) := by
  -- Proof comment: the ambient operator was defined as the `Lp` class of this indicator
  -- function, so the almost-everywhere statement is the canonical `toLp` coercion formula.
  simpa [processLpCutoffBefore, processLpCutoffBeforeLinearMap, processLpCutoffBeforeFun] using
    MemLp.coeFn_toLp (memLp_processLpCutoffBefore μ t f)

/-- Cutting off a globally square-integrable predictable simple
process at a deterministic time stays in ambient `L²(μ ⊗ dt)`. -/
private theorem memLp_predictableSimpleProcessCutoffBefore
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal)
    (K : MeasureTheory.PredictableSimpleProcess ℱ)
    (hK_memLp :
      MemLp (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ)) (2 : ℝ≥0∞)
        (MeasureTheory.processMeasure μ)) :
    MemLp
      (MeasureTheory.processToTimeSpaceFun
        ((PredictableSimpleProcess.cutoffBefore K t :
            MeasureTheory.PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ))
      (2 : ℝ≥0∞) (MeasureTheory.processMeasure μ) := by
  have hCut_memLp :
      MemLp
        (MeasureTheory.processToTimeSpaceFun
          (cutoffBeforeDeterministicTime t (K : NNReal → Ω → ℝ)))
        (2 : ℝ≥0∞) (MeasureTheory.processMeasure μ) := by
    -- Proof comment: on `Ω × ℝ`, the deterministic cutoff is exactly the indicator cutoff.
    simpa [processToTimeSpaceFun_cutoffBeforeDeterministicTime] using
      hK_memLp.indicator (measurableSet_processLpCutoffSet (Ω := Ω) t).nullMeasurableSet
  rw [PredictableSimpleProcess.cutoffBefore_coe (K := K) (t := t)]
  exact hCut_memLp

/-- The ambient deterministic-time cutoff agrees in `L²(μ ⊗ dt)`
with the cutoff predictable simple process. -/
private theorem processLpCutoffBefore_eq_predictableSimpleProcessToL2
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal)
    (K : MeasureTheory.PredictableSimpleProcess ℱ)
    (hK_memLp :
      MemLp (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ)) (2 : ℝ≥0∞)
        (MeasureTheory.processMeasure μ))
    (hCut_simple_memLp :
      MemLp
        (MeasureTheory.processToTimeSpaceFun
          ((PredictableSimpleProcess.cutoffBefore K t :
              MeasureTheory.PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ))
        (2 : ℝ≥0∞) (MeasureTheory.processMeasure μ)) :
    processLpCutoffBefore μ t
        (hK_memLp.toLp (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ))) =
      ((MeasureTheory.predictableSimpleProcessToL2
          (PredictableSimpleProcess.cutoffBefore K t) hCut_simple_memLp :
          MeasureTheory.predictableSimpleProcessL2 ℱ μ) :
        Lp ℝ 2 (MeasureTheory.processMeasure μ)) := by
  apply MeasureTheory.Lp.ext
  have hIndicatorToK :
      Set.indicator (processLpCutoffSet (Ω := Ω) t)
          (fun x ↦
            ((hK_memLp.toLp (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ)) :
                Lp ℝ 2 (MeasureTheory.processMeasure μ)) :
                Ω × ℝ → ℝ) x) =ᵐ[MeasureTheory.processMeasure μ]
        Set.indicator (processLpCutoffSet (Ω := Ω) t)
          (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ)) := by
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp hK_memLp] with x hx
    by_cases hxt : x ∈ processLpCutoffSet (Ω := Ω) t
    · simp [hxt, hx]
    · simp [hxt]
  have hKToCut :
      Set.indicator (processLpCutoffSet (Ω := Ω) t)
          (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ)) =ᵐ[MeasureTheory.processMeasure μ]
        MeasureTheory.processToTimeSpaceFun
          ((PredictableSimpleProcess.cutoffBefore K t :
              MeasureTheory.PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ) := by
    exact Filter.EventuallyEq.of_eq <| by
      funext x
      simp [PredictableSimpleProcess.cutoffBefore_coe,
        processToTimeSpaceFun_cutoffBeforeDeterministicTime]
  have hCutToLp :
      ((((MeasureTheory.predictableSimpleProcessToL2
            (PredictableSimpleProcess.cutoffBefore K t) hCut_simple_memLp :
            MeasureTheory.predictableSimpleProcessL2 ℱ μ) :
          Lp ℝ 2 (MeasureTheory.processMeasure μ)) : Ω × ℝ → ℝ)) =ᵐ[MeasureTheory.processMeasure μ]
        MeasureTheory.processToTimeSpaceFun
          ((PredictableSimpleProcess.cutoffBefore K t :
              MeasureTheory.PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ) := by
    simpa [MeasureTheory.predictableSimpleProcessToL2_coe] using
      MeasureTheory.MemLp.coeFn_toLp hCut_simple_memLp
  exact (processLpCutoffBefore_coeFn μ t
    (hK_memLp.toLp (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ)))).trans
      (hIndicatorToK.trans (hKToCut.trans hCutToLp.symm))

/-- On globally square-integrable predictable simple integrands, the
ambient deterministic-time cutoff stays inside the canonical `L²(μ ⊗ dt)` subspace. -/
private theorem processLpCutoffBefore_map_le_predictableSimpleProcessL2
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal) :
    (MeasureTheory.predictableSimpleProcessL2 ℱ μ).map
        (processLpCutoffBefore μ t).toLinearMap ≤
      MeasureTheory.predictableSimpleProcessL2 ℱ μ := by
  intro H hH
  rcases hH with ⟨H', hH', rfl⟩
  rcases hH' with ⟨K, hK_memLp, rfl⟩
  have hCut_simple_memLp :
      MemLp
        (MeasureTheory.processToTimeSpaceFun
          ((PredictableSimpleProcess.cutoffBefore K t :
              MeasureTheory.PredictableSimpleProcess ℱ) : NNReal → Ω → ℝ))
        (2 : ℝ≥0∞) (MeasureTheory.processMeasure μ) :=
    memLp_predictableSimpleProcessCutoffBefore t K hK_memLp
  have hCut_eq :
      processLpCutoffBefore μ t
          (hK_memLp.toLp (MeasureTheory.processToTimeSpaceFun (K : NNReal → Ω → ℝ))) =
        ((MeasureTheory.predictableSimpleProcessToL2
            (PredictableSimpleProcess.cutoffBefore K t) hCut_simple_memLp :
            MeasureTheory.predictableSimpleProcessL2 ℱ μ) :
          Lp ℝ 2 (MeasureTheory.processMeasure μ)) :=
    processLpCutoffBefore_eq_predictableSimpleProcessToL2 t K hK_memLp hCut_simple_memLp
  have hCut_mem :
      (((MeasureTheory.predictableSimpleProcessToL2
            (PredictableSimpleProcess.cutoffBefore K t) hCut_simple_memLp :
            MeasureTheory.predictableSimpleProcessL2 ℱ μ) :
          Lp ℝ 2 (MeasureTheory.processMeasure μ))) ∈
        (MeasureTheory.predictableSimpleProcessL2 ℱ μ :
          Set (Lp ℝ 2 (MeasureTheory.processMeasure μ))) :=
    (MeasureTheory.predictableSimpleProcessToL2
      (PredictableSimpleProcess.cutoffBefore K t) hCut_simple_memLp).2
  exact hCut_eq ▸ hCut_mem

/-- The realized closure of globally square-integrable predictable
simple integrands is invariant under the ambient deterministic-time cutoff. -/
private theorem processLpCutoffBefore_closure_invtSubmodule
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal) :
    PredictableSimpleProcessL2Closure ℱ μ ∈
      Module.End.invtSubmodule (processLpCutoffBefore μ t) := by
  have hsimple :
      predictableSimpleProcessL2 ℱ μ ∈ Module.End.invtSubmodule (processLpCutoffBefore μ t) := by
    rw [Module.End.mem_invtSubmodule_iff_map_le]
    exact processLpCutoffBefore_map_le_predictableSimpleProcessL2 (μ := μ) (ℱ := ℱ) t
  exact Submodule.topologicalClosure_mem_invtSubmodule hsimple

/-- The ambient deterministic-time cutoff of a closure point stays
in the realized closure of predictable simple integrands. -/
private theorem processLpCutoffBefore_mem_closure
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal)
    (H : PredictableSimpleProcessL2Closure ℱ μ) :
    processLpCutoffBefore μ t H ∈ PredictableSimpleProcessL2Closure ℱ μ := by
  have hclosure :
      PredictableSimpleProcessL2Closure ℱ μ ≤
        (PredictableSimpleProcessL2Closure ℱ μ).comap
          (processLpCutoffBefore μ t).toLinearMap :=
    processLpCutoffBefore_closure_invtSubmodule (μ := μ) (ℱ := ℱ) t
  exact hclosure H.2

/-- The canonical deterministic cutoff operator `H ↦ H^(t)` on the realized closure
`\overline{\mathcal E} ⊆ L²(μ ⊗ dt)`. -/
@[no_expose]
noncomputable def PredictableSimpleProcessL2Closure.cutoffBefore
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal) :
    PredictableSimpleProcessL2Closure ℱ μ →L[ℝ]
      PredictableSimpleProcessL2Closure ℱ μ :=
  ((processLpCutoffBefore μ t).comp (PredictableSimpleProcessL2Closure ℱ μ).subtypeL).codRestrict
    (PredictableSimpleProcessL2Closure ℱ μ)
    (processLpCutoffBefore_mem_closure t)

/-- Coercing the canonical cutoff operator on the closure to ambient `L²(μ ⊗ dt)` gives the
actual time-indicator cutoff `H · 1_[0,t]`. -/
theorem PredictableSimpleProcessL2Closure.cutoffBefore_coeFn
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} (t : NNReal)
    (H : PredictableSimpleProcessL2Closure ℱ μ) :
    (((MeasureTheory.PredictableSimpleProcessL2Closure.cutoffBefore t H :
          PredictableSimpleProcessL2Closure ℱ μ) :
        Lp ℝ 2 (processMeasure μ)) : Ω × ℝ → ℝ) =ᵐ[processMeasure μ]
      Set.indicator {x : Ω × ℝ | x.2 ≤ (t : ℝ)} fun x ↦
        (((H : PredictableSimpleProcessL2Closure ℱ μ) : Lp ℝ 2 (processMeasure μ)) x) := by
  -- Proof comment: the closure-side cutoff only packages the closure-membership proof; its
  -- ambient `L²` representative is exactly the cutoff image from the ambient operator.
  exact processLpCutoffBefore_coeFn μ t (H : Lp ℝ 2 (processMeasure μ))

end MeasureTheory
