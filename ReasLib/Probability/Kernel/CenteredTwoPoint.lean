/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Centered two-point kernels

`negativeNonnegativeTwoPointKernel` sends a pair `u < 0 ≤ v` to the law
with mass `v / (v - u)` at `u` and mass `-u / (v - u)` at `v`.
The weights center the law at zero, including the Dirac law when `v = 0`.
This family is a Markov kernel whose row at `(u, v)` has second moment `-u * v`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 22.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

/-- The explicit measure underlying the centered two-point law at support pair `(u,v)` with
`u < 0 ≤ v`. -/
private def negativeNonnegativeTwoPointMeasure
    (z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ)) : Measure ℝ :=
  let u : ℝ := z.1
  let v : ℝ := z.2
  ENNReal.ofReal (v / (v - u)) • Measure.dirac u +
    ENNReal.ofReal (-u / (v - u)) • Measure.dirac v

/-- Evaluating the explicit two-point fiber on a measurable set depends
measurably on the support pair. -/
private lemma measurable_negativeNonnegativeTwoPointMeasure_apply
    {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable
      (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦ negativeNonnegativeTwoPointMeasure z s) := by
  -- Proof comment: rewrite each Dirac evaluation as the indicator of membership in `s`, so the
  -- fiber mass is built from measurable coordinate maps by arithmetic operations.
  classical
  have hfst : Measurable (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦ (z.1 : ℝ)) := by
    fun_prop
  have hsnd : Measurable (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦ (z.2 : ℝ)) := by
    fun_prop
  have hdiracFst :
      Measurable
        (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦ Measure.dirac (z.1 : ℝ) s) := by
    simp_rw [Measure.dirac_apply' _ hs]
    exact ((measurable_const : Measurable (1 : ℝ → ENNReal)).indicator hs).comp hfst
  have hdiracSnd :
      Measurable
        (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦ Measure.dirac (z.2 : ℝ) s) := by
    simp_rw [Measure.dirac_apply' _ hs]
    exact ((measurable_const : Measurable (1 : ℝ → ENNReal)).indicator hs).comp hsnd
  have hweightFst :
      Measurable
        (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦
          ENNReal.ofReal ((z.2 : ℝ) / ((z.2 : ℝ) - (z.1 : ℝ)))) := by
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hweightSnd :
      Measurable
        (fun z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ) ↦
          ENNReal.ofReal (-(z.1 : ℝ) / ((z.2 : ℝ) - (z.1 : ℝ)))) := by
    exact Measurable.ennreal_ofReal (by fun_prop)
  simp only [negativeNonnegativeTwoPointMeasure, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul]
  exact (hweightFst.mul hdiracFst).add (hweightSnd.mul hdiracSnd)

/-- Each centered two-point fiber has total mass `1`. -/
private lemma negativeNonnegativeTwoPointMeasure_univ
    (z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ)) :
    negativeNonnegativeTwoPointMeasure z Set.univ = 1 := by
  -- Proof comment: both Dirac masses contribute total mass `1`, and the two zero-mean weights
  -- add up to `1` because `u < 0 ≤ v`.
  rcases z with ⟨u, v⟩
  have huv : (u : ℝ) < v := lt_of_lt_of_le u.2 v.2
  have hdenom : 0 < (v : ℝ) - (u : ℝ) := sub_pos.mpr huv
  have hweightFst_nonneg : 0 ≤ (v : ℝ) / ((v : ℝ) - (u : ℝ)) := by
    exact div_nonneg v.2 hdenom.le
  have hweightSnd_nonneg : 0 ≤ (-(u : ℝ)) / ((v : ℝ) - (u : ℝ)) := by
    exact div_nonneg (neg_nonneg.mpr u.2.le) hdenom.le
  have hsum :
      (v : ℝ) / ((v : ℝ) - (u : ℝ)) + (-(u : ℝ)) / ((v : ℝ) - (u : ℝ)) = 1 := by
    field_simp [hdenom.ne']
    ring
  rw [negativeNonnegativeTwoPointMeasure]
  rw [Measure.add_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul]
  have hsumENN :
      ENNReal.ofReal ((v : ℝ) / ((v : ℝ) - (u : ℝ))) +
        ENNReal.ofReal (-(u : ℝ) / ((v : ℝ) - (u : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_add hweightFst_nonneg hweightSnd_nonneg, hsum, ENNReal.ofReal_one]
  simpa using hsumENN

/-- The kernel sending `(u,v)` to the centered two-point law supported on `{u,v}`. -/
def negativeNonnegativeTwoPointKernel :
    Kernel (Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ)) ℝ where
  toFun := negativeNonnegativeTwoPointMeasure
  measurable' := by
    -- Proof comment: kernel measurability is exactly the measurable set-evaluation map proved
    -- for the explicit fiber formula above.
    exact Measure.measurable_of_measurable_coe _ fun s hs ↦
      measurable_negativeNonnegativeTwoPointMeasure_apply (s := s) hs

/-- At `z = (u,v)`, the kernel fiber is the explicit convex combination of the two Dirac masses
at `u` and `v` with zero-mean weights. -/
@[simp] theorem negativeNonnegativeTwoPointKernel_apply
    (u : Set.Iio (0 : ℝ)) (v : Set.Ici (0 : ℝ)) :
    negativeNonnegativeTwoPointKernel (u, v) =
      ENNReal.ofReal ((v : ℝ) / ((v : ℝ) - (u : ℝ))) • Measure.dirac (u : ℝ) +
        ENNReal.ofReal (-(u : ℝ) / ((v : ℝ) - (u : ℝ))) • Measure.dirac (v : ℝ) := by
  unfold negativeNonnegativeTwoPointKernel negativeNonnegativeTwoPointMeasure
  exact Eq.refl _

/-- The centered two-point family is a Markov kernel. -/
instance negativeNonnegativeTwoPointKernel_isMarkovKernel :
    IsMarkovKernel negativeNonnegativeTwoPointKernel := by
  -- Proof comment: each fiber is a probability measure because its total mass is exactly `1`.
  refine ⟨fun z ↦ ?_⟩
  change IsProbabilityMeasure (negativeNonnegativeTwoPointMeasure z)
  exact ⟨negativeNonnegativeTwoPointMeasure_univ z⟩

/-- The second moment of each centered two-point fiber is `-u v`. -/
theorem negativeNonnegativeTwoPointKernel_secondMoment
    (z : Set.Iio (0 : ℝ) × Set.Ici (0 : ℝ)) :
    ∫ x, x ^ 2 ∂negativeNonnegativeTwoPointKernel z = -((z.1 : ℝ) * z.2) := by
  -- Proof comment: evaluate the integral against the two Dirac masses and simplify the resulting
  -- rational identity using `u < 0 ≤ v`.
  rcases z with ⟨u, v⟩
  have huv : (u : ℝ) < v := lt_of_lt_of_le u.2 v.2
  have hdenom : 0 < (v : ℝ) - (u : ℝ) := sub_pos.mpr huv
  have hweightFst_nonneg : 0 ≤ (v : ℝ) / ((v : ℝ) - (u : ℝ)) := by
    exact div_nonneg v.2 hdenom.le
  have hweightSnd_nonneg : 0 ≤ (-(u : ℝ)) / ((v : ℝ) - (u : ℝ)) := by
    exact div_nonneg (neg_nonneg.mpr u.2.le) hdenom.le
  have huInt : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.dirac (u : ℝ)) := by
    exact integrable_dirac (by simp)
  have hvInt : Integrable (fun x : ℝ ↦ x ^ 2) (Measure.dirac (v : ℝ)) := by
    exact integrable_dirac (by simp)
  have huSmul :
      Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal ((v : ℝ) / ((v : ℝ) - (u : ℝ))) • Measure.dirac (u : ℝ)) := by
    exact huInt.smul_measure (by simp)
  have hvSmul :
      Integrable (fun x : ℝ ↦ x ^ 2)
        (ENNReal.ofReal (-(u : ℝ) / ((v : ℝ) - (u : ℝ))) • Measure.dirac (v : ℝ)) := by
    exact hvInt.smul_measure (by simp)
  rw [negativeNonnegativeTwoPointKernel_apply, integral_add_measure huSmul hvSmul,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal hweightFst_nonneg, ENNReal.toReal_ofReal hweightSnd_nonneg]
  simp only [smul_eq_mul]
  field_simp [hdenom.ne']
  ring

end ProbabilityTheory
