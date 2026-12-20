/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.IdentDistrib
public import ReasLib.MeasureTheory.Measure.NullSingleton
public import ReasLib.MeasureTheory.Measure.SubProbability
public import ReasLib.Probability.DiscreteLaw
public import ReasLib.Probability.Expectation
public import ReasLib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.AtTopBotIxx
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Cumulative distribution functions on the real line

`finiteCdf` assigns to a finite measure the right-continuous function giving the
mass of each closed lower half-line. Taking the Lebesgue–Stieltjes measure
recovers the original measure. This correspondence gives bijections between
probability measures and distribution functions, and between subprobability
measures and defective distribution functions. The total mass is the supremum
of the cumulative function.

For real random variables the module relates distribution functions to laws,
expectations, densities, and probability mass functions. Jumps give singleton
masses, and the left limit uses open lower half-lines. For a nonempty finite
sample the empirical CDF and its left limit count the proportions at or below
and strictly below a threshold, respectively.
-/

public section

open MeasureTheory Filter

open scoped BigOperators MeasureTheory Topology

/-- A defective distribution function on `ℝ` is a Stieltjes function with values in `[0, 1]`
and limit `0` at `-∞`. -/
class IsDefectiveDistributionFunction (F : StieltjesFunction ℝ) : Prop where
  nonneg : ∀ x : ℝ, 0 ≤ F x
  le_one : ∀ x : ℝ, F x ≤ 1
  tendsto_atBot_zero : Tendsto F atBot (nhds 0)

/-- A probability distribution function on `ℝ` is a Stieltjes function with values in
`[0, 1]`, limit `0` at `-∞`, and limit `1` at `+∞`. -/
class IsDistributionFunction (F : StieltjesFunction ℝ) : Prop extends
    IsDefectiveDistributionFunction F where
  tendsto_atTop_one : Tendsto F atTop (nhds 1)

/-- A defective distribution function induces a finite Lebesgue–Stieltjes measure. -/
instance IsDefectiveDistributionFunction.isFiniteMeasure (F : StieltjesFunction ℝ)
    [hF : IsDefectiveDistributionFunction F] : IsFiniteMeasure F.measure := by
  have h_abs : ∀ x, |F x| ≤ (1 : ℝ) := fun x ↦ by
    rw [abs_of_nonneg (hF.nonneg x)]
    exact hF.le_one x
  exact F.isFiniteMeasure_of_forall_abs_le h_abs

/-- A distribution function induces a probability measure via its Lebesgue–Stieltjes measure. -/
instance IsDistributionFunction.isProbabilityMeasure (F : StieltjesFunction ℝ)
    [hF : IsDistributionFunction F] : IsProbabilityMeasure F.measure :=
  F.isProbabilityMeasure hF.toIsDefectiveDistributionFunction.tendsto_atBot_zero
    hF.tendsto_atTop_one

namespace StieltjesFunction

open Set

/-- The zero Stieltjes function is a defective distribution function. -/
instance instIsDefectiveDistributionFunction_zero :
    IsDefectiveDistributionFunction (0 : StieltjesFunction ℝ) where
  nonneg _ := by simp
  le_one _ := by simp
  tendsto_atBot_zero := tendsto_const_nhds

/-- The constant Stieltjes function `1` violates the left-tail limit required of a defective
distribution function. -/
theorem not_isDefectiveDistributionFunction_const_one :
    ¬ IsDefectiveDistributionFunction (StieltjesFunction.const ℝ 1) := by
  intro h
  have h_const :
      Tendsto (StieltjesFunction.const ℝ 1) atBot (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have h_eq : (1 : ℝ) = 0 := tendsto_nhds_unique h_const h.tendsto_atBot_zero
  exact one_ne_zero h_eq

/-- The constant Stieltjes function `1` is not a distribution function, since its left-tail
limit is `1`. -/
theorem not_isDistributionFunction_const_one :
    ¬ IsDistributionFunction (StieltjesFunction.const ℝ 1) :=
  fun h ↦ not_isDefectiveDistributionFunction_const_one h.toIsDefectiveDistributionFunction

/-- For a defective distribution function, the supremum of its range is the real
total mass of the associated Lebesgue--Stieltjes measure. -/
theorem sSup_range_eq_measure_univ_toReal (F : StieltjesFunction ℝ)
    [hF : IsDefectiveDistributionFunction F] :
    sSup (range F) = (F.measure univ).toReal := by
  have h_atTop : Tendsto F atTop (𝓝 (sSup (range F))) := by
    simpa [sSup_range] using
      (tendsto_atTop_ciSup F.mono
        ⟨1, fun y hy ↦ by
          rcases hy with ⟨x, rfl⟩
          exact hF.le_one x⟩)
  have h_nonneg : 0 ≤ sSup (range F) := by
    refine le_trans (hF.nonneg 0) ?_
    exact le_csSup
      ⟨1, fun y hy ↦ by
        rcases hy with ⟨x, rfl⟩
        exact hF.le_one x⟩
      (mem_range_self 0)
  rw [F.measure_univ hF.tendsto_atBot_zero h_atTop]
  simp [h_nonneg]

/-- Every value of a defective distribution function is bounded by
its endpoint mass. -/
theorem le_measure_univ_toReal (G : StieltjesFunction ℝ)
    [hG : IsDefectiveDistributionFunction G] (x : ℝ) :
    G x ≤ (G.measure univ).toReal := by
  -- Rewrite the endpoint mass as the supremum of the range and compare with a range element.
  rw [← sSup_range_eq_measure_univ_toReal G]
  exact le_csSup
    ⟨1, fun y hy ↦ by
      rcases hy with ⟨z, rfl⟩
      exact hG.le_one z⟩
    (mem_range_self x)

end StieltjesFunction

/-- The Lebesgue–Stieltjes measure of a defective distribution function has total mass at most
`1`. -/
instance IsDefectiveDistributionFunction.isSubProbabilityMeasure
    (F : StieltjesFunction ℝ) [hF : IsDefectiveDistributionFunction F] :
    IsSubProbabilityMeasure F.measure := by
  have h_sup : sSup (Set.range F) ≤ 1 := by
    refine csSup_le ⟨F 0, Set.mem_range_self 0⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hF.le_one x
  rw [StieltjesFunction.sSup_range_eq_measure_univ_toReal F] at h_sup
  refine ⟨?_⟩
  calc
    F.measure Set.univ = ENNReal.ofReal ((F.measure Set.univ).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top F.measure Set.univ)).symm
    _ ≤ ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_le_ofReal h_sup
    _ = 1 := ENNReal.ofReal_one

namespace ProbabilityTheory

/-- The canonical cdf of a real probability measure is a distribution function. -/
instance instIsDistributionFunction_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsDistributionFunction (cdf μ) where
  toIsDefectiveDistributionFunction :=
    { nonneg := cdf_nonneg μ
      le_one := cdf_le_one μ
      tendsto_atBot_zero := tendsto_cdf_atBot μ }
  tendsto_atTop_one := tendsto_cdf_atTop μ

/-- For a finite real measure, the cumulative mass function `x ↦ μ.real (Set.Iic x)` is monotone.
-/
private theorem monotone_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Monotone (fun x : ℝ ↦ μ.real (Set.Iic x)) := by
  intro a b hab
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hab)

/-- The distribution function attached to a finite real measure, viewed as a Stieltjes function.
-/
noncomputable def finiteCdf (μ : Measure ℝ) [hfinite : IsFiniteMeasure μ] :
    StieltjesFunction ℝ :=
  (monotone_measureReal_Iic μ).stieltjesFunction

/-- The cumulative mass function of a finite real measure is
right-continuous on `ℝ`. -/
theorem tendsto_measureReal_Iic_nhdsGT (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Tendsto (fun y : ℝ ↦ μ.real (Set.Iic y)) (𝓝[>] x) (𝓝 (μ.real (Set.Iic x))) := by
  -- Re-index the right neighborhood by the subtype `Ioi x`, so continuity from above applies
  -- directly to the decreasing family of rays `Iic y`.
  have h_measure_sub :
      Tendsto (fun y : Set.Ioi x => μ (Set.Iic (y : ℝ))) atBot
        (𝓝 (μ (⋂ y : Set.Ioi x, Set.Iic (y : ℝ)))) := by
    refine tendsto_measure_iInter_atBot (μ := μ)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet) ?_ ?_
    · intro a b hab
      exact Set.Iic_subset_Iic.mpr hab
    · refine ⟨⟨x + 1, lt_add_of_pos_right x zero_lt_one⟩, measure_ne_top μ _⟩
  have h_inter : (⋂ y : Set.Ioi x, Set.Iic (y : ℝ)) = Set.Iic x := by
    -- Intersecting all right-shifted rays recovers the original closed ray.
    ext z
    constructor
    · intro hz
      simp only [Set.mem_iInter, Set.mem_Iic] at hz ⊢
      by_contra hzx
      have hzx' : x < z := lt_of_not_ge hzx
      obtain ⟨y, hxy, hyz⟩ := exists_between hzx'
      exact not_le_of_gt hyz (hz ⟨y, hxy⟩)
    · intro hz
      simp only [Set.mem_iInter, Set.mem_Iic] at hz ⊢
      intro y
      exact hz.trans y.2.le
  have h_real_sub :
      Tendsto (fun y : Set.Ioi x => μ.real (Set.Iic (y : ℝ))) atBot
        (𝓝 (μ.real (Set.Iic x))) := by
    -- After identifying the intersection, pass from `μ` to `μ.real` via `ENNReal.toReal`.
    rw [h_inter] at h_measure_sub
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Iic x))).comp h_measure_sub
  simpa using
    (tendsto_comp_coe_Ioi_atBot (f := fun y : ℝ ↦ μ.real (Set.Iic y)) (a := x)).1 h_real_sub

/-- The cumulative mass function of a finite real measure tends to `0`
at `-∞`. -/
theorem tendsto_measureReal_Iic_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun x : ℝ ↦ μ.real (Set.Iic x)) atBot (𝓝 0) := by
  -- Continuity from above identifies the limit with the measure of the total intersection.
  have h_measure :
      Tendsto (fun x : ℝ ↦ μ (Set.Iic x)) atBot (𝓝 (μ (⋂ y : ℝ, Set.Iic y))) := by
    refine tendsto_measure_iInter_atBot (μ := μ)
      (fun _ ↦ measurableSet_Iic.nullMeasurableSet) ?_ ?_
    · intro a b hab
      exact Set.Iic_subset_Iic.mpr hab
    · exact ⟨0, measure_ne_top μ _⟩
  have h_inter : (⋂ y : ℝ, Set.Iic y) = (∅ : Set ℝ) := by
    -- No real number lies below every real number.
    ext z
    constructor
    · intro hz
      simp only [Set.mem_iInter, Set.mem_Iic] at hz
      have h_not : ¬ z ≤ z - 1 := by linarith
      exact h_not (hz (z - 1))
    · intro hz
      simp at hz
  rw [h_inter, measure_empty] at h_measure
  -- Passing to `μ.real` turns the `ENNReal` limit `0` into the real limit `0`.
  simpa [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_measure

-- Proof sketch: identify the right-limit regularization defining `finiteCdf`
-- with the actual cumulative mass function `x ↦ μ.real (Set.Iic x)` using right-continuity from
-- above for the finite measure of the rays `Set.Iic x`.
/-- The distribution function attached to a finite real measure evaluates to the cumulative mass
`μ (-∞, x]`, encoded as `μ.real (Set.Iic x)`. -/
theorem finiteCdf_apply (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    finiteCdf μ x = μ.real (Set.Iic x) := by
  -- The Stieltjes regularization agrees with the original cumulative mass function because that
  -- function is already right-continuous.
  rw [finiteCdf, Monotone.stieltjesFunction_eq]
  exact rightLim_eq_of_tendsto (tendsto_measureReal_Iic_nhdsGT μ x)

/-- For a real probability measure, the finite-measure distribution function agrees with the
canonical cdf. -/
theorem cdf_eq_finiteCdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ProbabilityTheory.cdf μ = finiteCdf μ := by
  ext x
  rw [finiteCdf_apply, ProbabilityTheory.cdf_eq_real]

/-- The distribution function attached to a real probability measure is a distribution function. -/
instance instIsDistributionFunction_finiteCdf (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsDistributionFunction (finiteCdf μ) := by
  rw [← cdf_eq_finiteCdf μ]
  infer_instance

/-- The distribution function attached to a real sub-probability measure is defective. -/
instance instIsDefectiveDistributionFunction_finiteCdf (μ : Measure ℝ)
    [hμ : IsSubProbabilityMeasure μ] :
    IsDefectiveDistributionFunction (finiteCdf μ) := by
  constructor
  · intro x
    -- The cumulative mass of a measurable set is nonnegative.
    rw [finiteCdf_apply]
    exact measureReal_nonneg
  · intro x
    -- Every ray `Iic x` sits inside `univ`, so its mass is bounded by the total mass.
    rw [finiteCdf_apply]
    calc
      μ.real (Set.Iic x) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ ≤ 1 := by
        rw [measureReal_def]
        have hμ_le : μ Set.univ ≤ ENNReal.ofReal (1 : ℝ) := by
          simpa using (hμ.measure_univ_le_one)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one hμ_le
  · -- The mass of `Iic x` vanishes as `x → -∞`.
    convert tendsto_measureReal_Iic_atBot μ using 1
    ext x
    exact finiteCdf_apply μ x

/-- A real sub-probability measure gives rise to a defective distribution function. -/
theorem isDefectiveDistributionFunction_finiteCdf
    (μ : Measure ℝ) (hμ : IsSubProbabilityMeasure μ) :
    IsDefectiveDistributionFunction
      (finiteCdf μ (hfinite := IsSubProbabilityMeasure.isFiniteMeasure μ (hμ := hμ))) :=
  instIsDefectiveDistributionFunction_finiteCdf μ (hμ := hμ)

/-- The Lebesgue–Stieltjes measure of the cumulative function of a finite real measure
recovers the measure. -/
theorem finiteCdf_measure (μ : Measure ℝ) [hfinite : IsFiniteMeasure μ] :
    (finiteCdf μ).measure = μ := by
  have h_bot : Tendsto (finiteCdf μ) atBot (𝓝 0) := by
    convert tendsto_measureReal_Iic_atBot μ using 1
    ext x
    exact finiteCdf_apply μ x
  symm
  refine Measure.ext_of_Iic μ (finiteCdf μ).measure fun a ↦ ?_
  rw [StieltjesFunction.measure_Iic _ h_bot, sub_zero, finiteCdf_apply,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- The cumulative function of a sub-probability measure using its stored mass bound. -/
private noncomputable abbrev subprobabilityFiniteCdf
    (μ : {μ : Measure ℝ // IsSubProbabilityMeasure μ}) : StieltjesFunction ℝ :=
  finiteCdf μ.1 (hfinite := IsSubProbabilityMeasure.isFiniteMeasure μ.1 (hμ := μ.2))

/-- The cumulative function of the Lebesgue–Stieltjes measure of a defective distribution
function. -/
private noncomputable abbrev defectiveMeasureFiniteCdf
    (F : {F : StieltjesFunction ℝ // IsDefectiveDistributionFunction F}) : StieltjesFunction ℝ :=
  finiteCdf F.1.measure (hfinite := IsDefectiveDistributionFunction.isFiniteMeasure F.1 (hF := F.2))

/-- The cumulative function of a sub-probability measure is defective. -/
private theorem isDefectiveDistributionFunction_subprobabilityFiniteCdf
    (μ : {μ : Measure ℝ // IsSubProbabilityMeasure μ}) :
    IsDefectiveDistributionFunction (subprobabilityFiniteCdf μ) :=
  isDefectiveDistributionFunction_finiteCdf μ.1 μ.2

/-- The cumulative function of the Lebesgue–Stieltjes measure of a defective distribution
function is defective. -/
private theorem isDefectiveDistributionFunction_defectiveMeasureFiniteCdf
    (F : {F : StieltjesFunction ℝ // IsDefectiveDistributionFunction F}) :
    IsDefectiveDistributionFunction (defectiveMeasureFiniteCdf F) :=
  isDefectiveDistributionFunction_finiteCdf F.1.measure
    (IsDefectiveDistributionFunction.isSubProbabilityMeasure F.1 (hF := F.2))

/-- Probability measures on `ℝ` are in bijection with distribution functions via the canonical
CDF and Lebesgue–Stieltjes measure. -/
noncomputable def cdfEquiv :
    ProbabilityMeasure ℝ ≃ {F : StieltjesFunction ℝ // IsDistributionFunction F} where
  toFun μ := ⟨cdf μ, inferInstance⟩
  invFun F := ⟨F.1.measure, IsDistributionFunction.isProbabilityMeasure F.1 (hF := F.2)⟩
  left_inv μ := by
    apply ProbabilityMeasure.toMeasure_injective
    exact measure_cdf (μ : Measure ℝ)
  right_inv F := by
    apply Subtype.ext
    exact cdf_measure_stieltjesFunction F.1
      F.2.toIsDefectiveDistributionFunction.tendsto_atBot_zero F.2.tendsto_atTop_one

/-- The forward probability correspondence gives the canonical CDF. -/
theorem cdfEquiv_apply (μ : ProbabilityMeasure ℝ) : (cdfEquiv μ).1 = cdf μ := by
  rfl

/-- The inverse probability correspondence gives the Lebesgue–Stieltjes measure. -/
theorem cdfEquiv_symm_apply (F : {F : StieltjesFunction ℝ // IsDistributionFunction F}) :
    (cdfEquiv.symm F : Measure ℝ) = F.1.measure := by
  rfl

/-- Taking the Lebesgue–Stieltjes measure of a sub-probability measure's cumulative function
recovers the original sub-probability measure. -/
private theorem subprobabilityCdf_left_inv
    (μ : {μ : Measure ℝ // IsSubProbabilityMeasure μ}) :
    ⟨(subprobabilityFiniteCdf μ).measure,
      IsDefectiveDistributionFunction.isSubProbabilityMeasure _
        (hF := isDefectiveDistributionFunction_subprobabilityFiniteCdf μ)⟩ = μ := by
  apply Subtype.ext
  exact finiteCdf_measure μ.1 (hfinite := IsSubProbabilityMeasure.isFiniteMeasure μ.1 (hμ := μ.2))

/-- The cumulative function of the Lebesgue–Stieltjes measure of a defective distribution
function recovers the original function. -/
private theorem subprobabilityCdf_right_inv
    (F : {F : StieltjesFunction ℝ // IsDefectiveDistributionFunction F}) :
    ⟨defectiveMeasureFiniteCdf F, isDefectiveDistributionFunction_defectiveMeasureFiniteCdf F⟩ =
      F := by
  apply Subtype.ext
  ext x
  change defectiveMeasureFiniteCdf F x = F.1 x
  rw [defectiveMeasureFiniteCdf, finiteCdf_apply, measureReal_def,
    StieltjesFunction.measure_Iic _ F.2.tendsto_atBot_zero, sub_zero,
    ENNReal.toReal_ofReal (F.2.nonneg x)]

/-- Real sub-probability measures are in bijection with defective distribution functions via the
finite-measure CDF and Lebesgue–Stieltjes measure. -/
noncomputable def subprobabilityCdfEquiv :
    {μ : Measure ℝ // IsSubProbabilityMeasure μ} ≃
      {F : StieltjesFunction ℝ // IsDefectiveDistributionFunction F} where
  toFun μ := ⟨subprobabilityFiniteCdf μ, isDefectiveDistributionFunction_subprobabilityFiniteCdf μ⟩
  invFun F := ⟨F.1.measure, IsDefectiveDistributionFunction.isSubProbabilityMeasure F.1 (hF := F.2)⟩
  left_inv := subprobabilityCdf_left_inv
  right_inv := subprobabilityCdf_right_inv

/-- The forward sub-probability correspondence gives the finite-measure CDF. -/
theorem subprobabilityCdfEquiv_apply (μ : {μ : Measure ℝ // IsSubProbabilityMeasure μ}) :
    (subprobabilityCdfEquiv μ).1 =
      finiteCdf μ.1 (hfinite := IsSubProbabilityMeasure.isFiniteMeasure μ.1 (hμ := μ.2)) := by
  rfl

/-- The inverse sub-probability correspondence gives the Lebesgue–Stieltjes measure. -/
theorem subprobabilityCdfEquiv_symm_apply
    (F : {F : StieltjesFunction ℝ // IsDefectiveDistributionFunction F}) :
    (subprobabilityCdfEquiv.symm F).1 = F.1.measure := by
  rfl

/-- The cumulative-mass assignment is a bijection from real probability measures to distribution
functions and from real sub-probability measures to defective distribution functions. -/
theorem cdf_bijective :
    Function.Bijective cdfEquiv ∧ Function.Bijective subprobabilityCdfEquiv :=
  ⟨cdfEquiv.bijective, subprobabilityCdfEquiv.bijective⟩

universe u v

section

open scoped ENNReal

variable {Ω : Type u} {n : ℕ}

/-- The normalized finite empirical measure attached to the sample values
`X₁(ω), …, X_{n+1}(ω)`. -/
private noncomputable def empiricalMeasure (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (X i ω)

private theorem empiricalMeasure_isProbabilityMeasure (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    IsProbabilityMeasure (empiricalMeasure X ω) := by
  refine ⟨?_⟩
  have hne : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have htop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := by simp
  rw [empiricalMeasure, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  simpa [Measure.dirac_apply_of_mem (Set.mem_univ _)] using ENNReal.inv_mul_cancel hne htop

/-- The empirical cumulative distribution function of a finite real sample family `X` maps
`ω` to the CDF of the normalized Dirac sum at the values `X i ω`. At a threshold `x` it gives
the average of the indicators `if X i ω ≤ x then 1 else 0`. -/
noncomputable def empiricalCDF (X : Fin (n + 1) → Ω → ℝ) : Ω → ℝ → ℝ :=
  fun ω x ↦ cdf (empiricalMeasure X ω) x

/-- The empirical cumulative distribution function takes values in the unit interval. -/
theorem empiricalCDF_mem_Icc (X : Fin (n + 1) → Ω → ℝ) (x : ℝ) (ω : Ω) :
    empiricalCDF X ω x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cdf_nonneg (empiricalMeasure X ω) x, cdf_le_one (empiricalMeasure X ω) x⟩

/-- At `x`, the empirical cumulative distribution function is the average of the indicators
that the sample values at `ω` belong to the closed lower ray `Set.Iic x`. -/
theorem empiricalCDF_apply (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) (x : ℝ) :
    empiricalCDF X ω x =
      (∑ i : Fin (n + 1), if X i ω ≤ x then (1 : ℝ) else 0) / (n + 1 : ℝ) := by
  have hdirac :
      ((∑ i : Fin (n + 1), Measure.dirac (X i ω)) (Set.Iic x)).toReal =
        ∑ i : Fin (n + 1), if X i ω ≤ x then (1 : ℝ) else 0 := by
    rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply]
    by_cases hix : X i ω ≤ x <;> simp [hix]
  have hnat : ((n + 1 : ℕ) : ℝ≥0∞).toReal = (n + 1 : ℝ) := by
    simpa using ENNReal.toReal_natCast (n + 1)
  rw [empiricalCDF, @cdf_eq_real _ (empiricalMeasure_isProbabilityMeasure X ω) x, measureReal_def,
    empiricalMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, hdirac,
    ENNReal.toReal_inv, hnat, div_eq_mul_inv, mul_comm]

/-- The empirical CDF is monotone in the threshold. -/
theorem monotone_empiricalCDF (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    Monotone (empiricalCDF X ω) :=
  monotone_cdf (empiricalMeasure X ω)

/-- The open empirical CDF averages the indicators of the strict lower
intervals `(-∞, x)`. -/
noncomputable def empiricalCDFLeft
    (X : Fin (n + 1) → Ω → ℝ) : Ω → ℝ → ℝ :=
  fun ω x ↦
    (∑ i : Fin (n + 1), if X i ω < x then (1 : ℝ) else 0) / (n + 1 : ℝ)

/-- The open empirical CDF is the empirical average of the strict
lower-interval indicators. -/
theorem empiricalCDFLeft_apply
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) (x : ℝ) :
    empiricalCDFLeft X ω x =
      (∑ i : Fin (n + 1), if X i ω < x then (1 : ℝ) else 0) / (n + 1 : ℝ) := by
  rw [empiricalCDFLeft]

private theorem leftLim_cdf_eq_real_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Function.leftLim (cdf μ) x = μ.real (Set.Iio x) := by
  have hmeasure : (cdf μ).measure (Set.Iio x) = μ (Set.Iio x) := by rw [measure_cdf]
  have hleft : (cdf μ).measure (Set.Iio x) = ENNReal.ofReal (Function.leftLim (cdf μ) x) := by
    simpa using (cdf μ).measure_Iio (tendsto_cdf_atBot μ) x
  obtain ⟨y, hy⟩ := exists_lt x
  have hnonneg : 0 ≤ Function.leftLim (cdf μ) x :=
    (cdf_nonneg μ y).trans ((monotone_cdf μ).le_leftLim hy)
  rw [hmeasure] at hleft
  rw [measureReal_def, hleft, ENNReal.toReal_ofReal hnonneg]

/-- The left limit of the empirical CDF at `x` is the fraction of the sample strictly below `x`. -/
theorem leftLim_empiricalCDF (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) (x : ℝ) :
    Function.leftLim (empiricalCDF X ω) x = empiricalCDFLeft X ω x := by
  have hdirac :
      ((∑ i : Fin (n + 1), Measure.dirac (X i ω)) (Set.Iio x)).toReal =
        ∑ i : Fin (n + 1), if X i ω < x then (1 : ℝ) else 0 := by
    rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_apply]
    by_cases hix : X i ω < x <;> simp [hix]
  have hnat : ((n + 1 : ℕ) : ℝ≥0∞).toReal = (n + 1 : ℝ) := by
    simpa using ENNReal.toReal_natCast (n + 1)
  change Function.leftLim (cdf (empiricalMeasure X ω)) x = empiricalCDFLeft X ω x
  rw [@leftLim_cdf_eq_real_Iio _ (empiricalMeasure_isProbabilityMeasure X ω) x,
    empiricalCDFLeft_apply, measureReal_def, empiricalMeasure, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, hdirac, ENNReal.toReal_inv, hnat, div_eq_mul_inv, mul_comm]

/-- If `x < y`, then the closed empirical CDF at `x` is bounded by the
open empirical CDF at `y`. -/
theorem empiricalCDF_le_empiricalCDFLeft_of_lt
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) {x y : ℝ} (hxy : x < y) :
    empiricalCDF X ω x ≤ empiricalCDFLeft X ω y := by
  rw [empiricalCDF_apply, empiricalCDFLeft_apply]
  have hsum :
      ∑ i : Fin (n + 1), (if X i ω ≤ x then (1 : ℝ) else 0) ≤
        ∑ i : Fin (n + 1), (if X i ω < y then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    by_cases hix : X i ω ≤ x
    · have hiy : X i ω < y := lt_of_le_of_lt hix hxy
      simp [hix, hiy]
    · by_cases hiy : X i ω < y
      · simp [hix, hiy]
      · simp [hix, hiy]
  exact div_le_div_of_nonneg_right hsum (by positivity)

end

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If a real random variable `X` has law `μ` under a probability measure `P`, the cumulative
distribution function of `μ` at `x` is the probability of the event `X ≤ x`. -/
theorem HasLaw.cdf_eq_real_preimage_Iic {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {μ : Measure ℝ} (hX : HasLaw X μ P) (x : ℝ) :
    cdf μ x = P.real (X ⁻¹' Set.Iic x) := by
  have hμ : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  calc
    cdf μ x = μ.real (Set.Iic x) := @cdf_eq_real μ hμ x
    _ = P.real (X ⁻¹' Set.Iic x) :=
      (hX.measureReal_eq (p := fun y : ℝ => y ≤ x) measurableSet_Iic).symm

/-- For a measurable real random variable `X` under a probability measure `P`, the cumulative
distribution function of the pushforward law `P.map X` at `x` is the probability of the event
`X ≤ x`. -/
theorem cdf_map_eq_real_preimage_Iic (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (x : ℝ) :
    cdf (P.map X) x = P.real (X ⁻¹' Set.Iic x) :=
  (hasLaw_map hX.aemeasurable).cdf_eq_real_preimage_Iic x

/-- For a measurable real random variable `Y` under a probability measure `P`,
the left limit of the CDF of its law at `x` is the probability of `Y < x`. -/
theorem leftLim_cdf_map_eq_real_preimage_Iio
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (x : ℝ) :
    Function.leftLim (cdf (P.map Y)) x = P.real (Y ⁻¹' Set.Iio x) := by
  have hprob : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  rw [@leftLim_cdf_eq_real_Iio _ hprob x, map_measureReal_apply hY measurableSet_Iio]

/-- The Stieltjes measure of the cumulative distribution function of the law of a measurable
real random variable under a probability measure is the law itself. -/
theorem measure_cdf_map {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) : (cdf (μ.map X)).measure = μ.map X := by
  exact @measure_cdf (μ.map X) (Measure.isProbabilityMeasure_map hX.aemeasurable)

/-- Two measurable real random variables on possibly different probability spaces are identically
distributed exactly when their pushforward laws have the same cumulative distribution function. -/
theorem identDistrib_iff_cdf_eq
    {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    IdentDistrib X Y μ ν ↔ cdf (Measure.map X μ) = cdf (Measure.map Y ν) := by
  constructor
  · intro hXY
    exact congrArg cdf hXY.map_eq
  · intro hCDF
    refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
    calc
      Measure.map X μ = (cdf (Measure.map X μ)).measure := (measure_cdf_map hX).symm
      _ = (cdf (Measure.map Y ν)).measure := by
        rw [hCDF]
      _ = Measure.map Y ν := measure_cdf_map hY

/-- The expectation of a measurable real random variable under a probability measure equals the
integral of the identity against the Stieltjes measure of its law's cumulative distribution
function. -/
theorem integral_eq_integral_cdf {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) : μ[X] = ∫ x, x ∂(cdf (μ.map X)).measure := by
  rw [measure_cdf_map hX]
  exact integral_eq_integral_map hX

/-- If a real random variable `X` under a probability measure `μ` has a density with respect to
volume, the cumulative distribution function of its law at `x` is the real value of the
Lebesgue integral of its density over `Set.Iic x`. -/
theorem cdf_map_eq_setLIntegral_pdf {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    [HasPDF X μ] (x : ℝ) :
    cdf (μ.map X) x = (∫⁻ t in Set.Iic x, pdf X μ volume t ∂volume).toReal := by
  have hprob : IsProbabilityMeasure (μ.map X) :=
    Measure.isProbabilityMeasure_map (HasPDF.aemeasurable X μ volume)
  calc
    cdf (μ.map X) x = (μ.map X).real (Set.Iic x) := @cdf_eq_real (μ.map X) hprob x
    _ = (∫⁻ t in Set.Iic x, pdf X μ volume t ∂volume).toReal := by
      rw [measureReal_def, map_eq_setLIntegral_pdf X μ volume measurableSet_Iic]

/-- A real Stieltjes function `F` with limits `0` at `−∞` and `1` at `+∞` is the cumulative
distribution function of a measurable real random variable on the canonical Stieltjes
probability space with measure `F.measure`. The identity map realizes `F`. -/
theorem exists_measurable_cdf_map_eq
    (F : StieltjesFunction ℝ) (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1)) :
    ∃ X : ℝ → ℝ, Measurable X ∧ cdf (F.measure.map X) = F := by
  refine ⟨fun x ↦ x, ?_, ?_⟩
  · exact measurable_id'
  · -- The identity pushforward preserves the Stieltjes measure.
    rw [MeasureTheory.Measure.map_id']
    simpa using ProbabilityTheory.cdf_measure_stieltjesFunction F hF0 hF1

/-- The jump of the cumulative distribution function of a real probability measure at `x`
equals the real mass of the singleton `{x}`. -/
theorem cdf_sub_leftLim_eq_real_singleton (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    cdf ν x - Function.leftLim (cdf ν) x = ν.real {x} := by
  have hnonneg : 0 ≤ cdf ν x - Function.leftLim (cdf ν) x :=
    sub_nonneg.mpr ((monotone_cdf ν).leftLim_le le_rfl)
  calc
    cdf ν x - Function.leftLim (cdf ν) x = ((cdf ν).measure {x}).toReal := by
      rw [StieltjesFunction.measure_singleton, ENNReal.toReal_ofReal hnonneg]
    _ = ν.real {x} := by rw [measure_cdf, measureReal_def]

/-- The cumulative distribution function of a real probability measure that vanishes
on singletons is continuous. -/
theorem _root_.cdfContinuousOfNoAtoms (ρ : Measure ℝ) [NullSingletonClass ρ]
    [IsProbabilityMeasure ρ] : Continuous (cdf ρ) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hjump : cdf ρ x - Function.leftLim (cdf ρ) x = 0 := by
    rw [cdf_sub_leftLim_eq_real_singleton, measureReal_def, measure_singleton, ENNReal.toReal_zero]
  rw [(monotone_cdf ρ).continuousAt_iff_leftLim_eq_rightLim,
    StieltjesFunction.rightLim_eq]
  exact (sub_eq_zero.mp hjump).symm

namespace unitInterval

/-- For a probability measure on the unit interval that vanishes on singletons, the cumulative
distribution function of its pushforward to `ℝ` is continuous on the unit interval. -/
theorem continuous_cdf (ρ : Measure _root_.unitInterval) [NullSingletonClass ρ]
    [IsProbabilityMeasure ρ] :
    Continuous fun x : _root_.unitInterval ↦ ProbabilityTheory.cdf (ρ.map Subtype.val) x := by
  have he : MeasurableEmbedding ((↑) : _root_.unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  exact (@cdfContinuousOfNoAtoms (ρ.map Subtype.val)
    (he.nullSingletonClass_map ρ)
    (Measure.isProbabilityMeasure_map he.measurable.aemeasurable)).comp continuous_subtype_val

/-- A probability measure on the unit interval that vanishes on singletons realizes every
target mass in `[0, 1]` as the measure of an initial segment `Set.Icc 0 x`. -/
theorem exists_measure_Icc_eq (ρ : Measure _root_.unitInterval)
    [NullSingletonClass ρ] [IsProbabilityMeasure ρ] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ x : _root_.unitInterval, ρ (Set.Icc 0 x) = ENNReal.ofReal r := by
  let ν : Measure ℝ := ρ.map Subtype.val
  have hzero : ProbabilityTheory.cdf ν 0 = 0 := by
    -- The left endpoint contributes only the singleton `{0}`, which has zero mass.
    calc
      ProbabilityTheory.cdf ν 0 = ρ.real ({0} : Set _root_.unitInterval) := by
        simpa [ν] using (ProbabilityTheory.unitInterval.cdf_eq_real (μ := ρ) (0 : _root_.unitInterval))
      _ = 0 := by
        rw [measureReal_def]
        simp
  have hone : ProbabilityTheory.cdf ν 1 = 1 := by
    -- The full interval `Icc 0 1` is all of the unit interval.
    calc
      ProbabilityTheory.cdf ν 1 = ρ.real (Set.Icc 0 (1 : _root_.unitInterval)) := by
        simpa [ν] using (ProbabilityTheory.unitInterval.cdf_eq_real (μ := ρ) (1 : _root_.unitInterval))
      _ = 1 := by
        have hIcc : (Set.Icc 0 (1 : _root_.unitInterval) : Set _root_.unitInterval) = Set.univ := by
          ext x
          constructor
          · intro _
            simp
          · intro _
            exact ⟨x.2.1, x.2.2⟩
        rw [hIcc]
        simp [measureReal_def]
  have hr_mem : r ∈ Set.Icc (ProbabilityTheory.cdf ν 0) (ProbabilityTheory.cdf ν 1) := by
    rw [hzero, hone]
    exact ⟨hr0, hr1⟩
  have he : MeasurableEmbedding ((↑) : _root_.unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hcont : Continuous (ProbabilityTheory.cdf ν) :=
    @cdfContinuousOfNoAtoms ν (he.nullSingletonClass_map ρ)
      (Measure.isProbabilityMeasure_map he.measurable.aemeasurable)
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hr_mem
  refine ⟨⟨x, hx⟩, ?_⟩
  change ProbabilityTheory.cdf (ρ.map Subtype.val) (⟨x, hx⟩ : _root_.unitInterval) = r at hxr
  rw [← hxr, ProbabilityTheory.unitInterval.cdf_eq_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top ρ _)]

end unitInterval

end ProbabilityTheory

namespace PMF

open ProbabilityTheory

/-- The cumulative distribution function of a real probability mass function's measure at `x`
is the sum of its real masses at points at or below `x`. -/
theorem cdf_toMeasure_eq_tsum (p : PMF ℝ) (x : ℝ) :
    cdf p.toMeasure x = ∑' y, (Set.Iic x).indicator (fun t ↦ (p t).toReal) y := by
  have hfinite : ∀ y, (Set.Iic x).indicator p y ≠ ⊤ := by
    intro y
    by_cases hy : y ≤ x
    · simpa [Set.indicator, Set.mem_Iic, hy] using p.apply_ne_top y
    · simp [Set.indicator, Set.mem_Iic, hy]
  rw [cdf_eq_real, measureReal_def, PMF.toMeasure_apply_eq_tsum]
  rw [ENNReal.tsum_toReal_eq hfinite]
  apply tsum_congr
  intro y
  by_cases hy : y ≤ x <;> simp [Set.indicator, Set.mem_Iic, hy]

/-- The jump at `x` of the cumulative distribution function of a real probability mass
function's measure is the real point mass at `x`. -/
theorem cdf_toMeasure_sub_leftLim (p : PMF ℝ) (x : ℝ) :
    cdf p.toMeasure x - Function.leftLim (cdf p.toMeasure) x = (p x).toReal := by
  rw [cdf_sub_leftLim_eq_real_singleton, measureReal_def,
    p.toMeasure_apply_singleton x (measurableSet_singleton x)]

end PMF

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The cumulative distribution function of the law of a discrete real random variable at `x`
is the sum of the recovered real point masses at or below `x`. -/
theorem HasDiscreteLaw.cdf_map_eq_tsum (hX : HasDiscreteLaw μ X) (x : ℝ) :
    cdf (μ.map X) x = ∑' y, (Set.Iic x).indicator (fun t ↦ (hX.pmf t).toReal) y := by
  rw [hX.hasLaw_pmf.map_eq]
  exact hX.pmf.cdf_toMeasure_eq_tsum x

/-- The jump at `x` of the cumulative distribution function of the law of a discrete real
random variable is its recovered real point mass at `x`. -/
theorem HasDiscreteLaw.cdf_map_sub_leftLim (hX : HasDiscreteLaw μ X) (x : ℝ) :
    cdf (μ.map X) x - Function.leftLim (cdf (μ.map X)) x = (hX.pmf x).toReal := by
  rw [hX.hasLaw_pmf.map_eq]
  exact hX.pmf.cdf_toMeasure_sub_leftLim x

end ProbabilityTheory
