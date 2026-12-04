/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import ReasLib.Probability.DiscreteLaw
public import ReasLib.Probability.PMF.Real
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Joint cumulative distribution functions

`jointCdf` evaluates the real mass of a closed lower orthant in a finite real
product. For a random vector, this is the mass of the event that every
coordinate is at or below its threshold. Under independence it factors into
the product of the marginal CDFs, and for a discrete law it is the sum of the
point masses in the orthant.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

namespace ProbabilityTheory

universe u v

/-- The joint cumulative distribution function of a measure `ν` on a finite real product
is the real mass of the closed lower orthant at each threshold `x`,
`ν.real (Set.univ.pi fun i ↦ Set.Iic (x i))`. -/
def jointCdf
    {ι : Type v} [Fintype ι] (ν : MeasureTheory.Measure (ι → ℝ)) :
    (ι → ℝ) → ℝ :=
  fun x ↦ ν.real (Set.univ.pi fun i ↦ Set.Iic (x i))

/-- The joint cumulative distribution function at `x` is the real mass of the closed
lower orthant with coordinate thresholds `x i`. -/
theorem jointCdf_apply
    {ι : Type v} [Fintype ι] (ν : MeasureTheory.Measure (ι → ℝ)) (x : ι → ℝ) :
    jointCdf ν x = ν.real (Set.univ.pi fun i ↦ Set.Iic (x i)) := by
  -- This is exactly the defining equation of `jointCdf`.
  rfl

/-- If a finite real random vector `Y` has law `ν` under `μ`, the joint cumulative
distribution function of `ν` at `x` equals the real `μ`-mass of the event
`{ω | ∀ i, Y ω i ≤ x i}`. -/
theorem HasLaw.jointCdf_eq
    {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {ι : Type v} [Fintype ι] {Y : Ω → ι → ℝ} {ν : MeasureTheory.Measure (ι → ℝ)}
    (hY : HasLaw Y ν μ) (x : ι → ℝ) :
    jointCdf ν x = μ.real {ω | ∀ i, Y ω i ≤ x i} := by
  -- The simultaneous coordinate event is a product of closed rays.
  have hOrthant :
      (Set.univ.pi fun i ↦ Set.Iic (x i)) = {y : ι → ℝ | ∀ i, y i ≤ x i} := by
    ext y
    simp only [Set.mem_univ_pi, Set.mem_Iic, Set.mem_ofPred_eq]
  have hMeasurable : MeasurableSet {y : ι → ℝ | ∀ i, y i ≤ x i} := by
    rw [← hOrthant]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_Iic
  rw [jointCdf_apply, hOrthant]
  -- Transfer the real mass of the lower orthant to the source-space event.
  exact (hY.measureReal_eq (p := fun y : ι → ℝ ↦ ∀ i, y i ≤ x i) hMeasurable).symm

/-- The joint cumulative distribution function of a finite product of real probability
measures is the product of the coordinate cumulative distribution functions. -/
theorem jointCdf_pi
    {ι : Type v} [Fintype ι] (ν : ι → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (ν i)] (x : ι → ℝ) :
    jointCdf (MeasureTheory.Measure.pi ν) x = ∏ i, cdf (ν i) (x i) := by
  -- Expand the joint cdf to the lower-orthant probability under the product law.
  rw [jointCdf_apply, MeasureTheory.Measure.real_def, MeasureTheory.Measure.pi_pi,
    ENNReal.toReal_prod]
  -- Convert each one-dimensional lower-orthant probability to the corresponding cdf value.
  refine Finset.prod_congr rfl ?_
  intro i hi
  simpa [MeasureTheory.Measure.real_def] using (cdf_eq_real (μ := ν i) (x := x i)).symm

/-- Under a probability measure, the joint cumulative distribution function of independent,
almost-everywhere measurable real components is the product of their marginal cumulative
distribution functions. -/
theorem iIndepFun.jointCdf_eq_prod
    {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ι : Type v} [Fintype ι] {X : ι → Ω → ℝ}
    (hXm : ∀ i, AEMeasurable (X i) μ) (hX : iIndepFun X μ) (x : ι → ℝ) :
    jointCdf (MeasureTheory.Measure.map (fun ω i ↦ X i ω) μ) x =
      ∏ i, cdf (MeasureTheory.Measure.map (X i) μ) (x i) := by
  -- Independence identifies the joint pushforward law with the product of the marginals.
  rw [hX.map_fun_eq_pi_map hXm]
  -- Each marginal pushforward is a probability measure, so the product-law formula applies.
  have hProb :
      ∀ i, MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map (X i) μ) :=
    fun i ↦ MeasureTheory.Measure.isProbabilityMeasure_map (hXm i)
  simpa using
    (@jointCdf_pi ι _ (fun i ↦ MeasureTheory.Measure.map (X i) μ) hProb x)

end ProbabilityTheory

namespace PMF

open ProbabilityTheory

/-- The real mass assigned by `p` to the closed lower orthant at `x` is the sum of its real
point masses at vectors whose coordinates are all at or below those of `x`. -/
theorem toMeasure_real_lowerOrthant_eq_tsum
    {ι : Type v} [MeasurableSingletonClass (ι → ℝ)] (p : PMF (ι → ℝ)) (x : ι → ℝ) :
    p.toMeasure.real (Set.univ.pi fun i ↦ Set.Iic (x i)) =
      ∑' y, {y | ∀ i, y i ≤ x i}.indicator (fun y ↦ (p y).toReal) y := by
  have hOrthant :
      (Set.univ.pi fun i ↦ Set.Iic (x i)) = {y : ι → ℝ | ∀ i, y i ≤ x i} := by
    ext y
    simp only [Set.mem_univ_pi, Set.mem_Iic, Set.mem_ofPred_eq]
  rw [MeasureTheory.Measure.real_def, hOrthant]
  exact p.toMeasure_toReal_eq_tsum_indicator _

/-- The joint cumulative distribution function of a probability mass function on a finite real
product sums its real point masses in the closed lower orthant at `x`. -/
theorem jointCdf_toMeasure_eq_tsum
    {ι : Type v} [Fintype ι] (p : PMF (ι → ℝ)) (x : ι → ℝ) :
    jointCdf p.toMeasure x =
      ∑' y, {y | ∀ i, y i ≤ x i}.indicator (fun y ↦ (p y).toReal) y := by
  rw [jointCdf_apply]
  exact p.toMeasure_real_lowerOrthant_eq_tsum x

end PMF

namespace ProbabilityTheory

/-- The joint cumulative distribution function of a discrete finite real random vector under
`μ` at `x` sums the recovered real point masses at vectors `y` with `y i ≤ x i` for every
coordinate. -/
theorem HasDiscreteLaw.jointCdf_map_eq_tsum
    {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {ι : Type v} [Fintype ι] {Y : Ω → ι → ℝ} (hY : HasDiscreteLaw μ Y) (x : ι → ℝ) :
    jointCdf (MeasureTheory.Measure.map Y μ) x =
      ∑' y, {y | ∀ i, y i ≤ x i}.indicator (fun y ↦ (hY.pmf y).toReal) y := by
  rw [hY.map_eq_pmf]
  exact hY.pmf.jointCdf_toMeasure_eq_tsum x

end ProbabilityTheory
