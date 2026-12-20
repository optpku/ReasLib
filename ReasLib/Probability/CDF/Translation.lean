/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.CDF
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Monoid

/-!
# Translations of distribution functions

`StieltjesFunction.translate` sends a real Stieltjes function `F` to
`x ↦ F (x + a)`. Translation preserves both the defective and the ordinary
distribution-function properties. For an ordinary distribution function and
fixed `x`, the translates `F (x + n)` and `F (x - n)` tend to one and zero,
respectively.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
-/

public section

open Filter
open scoped Topology

noncomputable section

namespace StieltjesFunction

/-- Translating the input of a real Stieltjes function preserves continuity within each closed
right ray at its endpoint. -/
private theorem translate_rightContinuous (F : StieltjesFunction ℝ) (a x : ℝ) :
    ContinuousWithinAt (fun y : ℝ ↦ F (y + a)) (Set.Ici x) x := by
  have h_add : ContinuousWithinAt (fun y : ℝ ↦ y + a) (Set.Ici x) x :=
    (continuous_add_const a).continuousWithinAt
  have h_mapsTo : Set.MapsTo (fun y : ℝ ↦ y + a) (Set.Ici x) (Set.Ici (x + a)) := by
    intro y hy
    change x + a ≤ y + a
    exact add_le_add (Set.mem_Ici.mp hy) le_rfl
  exact ContinuousWithinAt.comp (F.right_continuous (x + a)) h_add h_mapsTo

/-- Translation of a real Stieltjes function by `a` sends `x` to `F (x + a)`. -/
def translate (F : StieltjesFunction ℝ) (a : ℝ) : StieltjesFunction ℝ :=
  { toFun := fun x ↦ F (x + a)
    mono' := F.mono.comp (monotone_id.add_const a)
    right_continuous' := translate_rightContinuous F a }

/-- Evaluating a translate at `x` amounts to evaluating the original function at `x + a`. -/
@[simp] theorem translate_apply (F : StieltjesFunction ℝ) (a x : ℝ) :
    F.translate a x = F (x + a) := by
  unfold translate
  rfl

/-- Translating a defective distribution function preserves its range bounds and its limit
`0` at `−∞`. -/
instance instIsDefectiveDistributionFunction_translate (F : StieltjesFunction ℝ)
    [hF : IsDefectiveDistributionFunction F] (a : ℝ) :
    IsDefectiveDistributionFunction (F.translate a) where
  nonneg x := by simpa only [translate_apply] using hF.nonneg (x + a)
  le_one x := by simpa only [translate_apply] using hF.le_one (x + a)
  tendsto_atBot_zero := by
    change Tendsto (fun x : ℝ ↦ F.translate a x) atBot (𝓝 0)
    simpa only [translate_apply, Function.comp_def, id_eq] using
      hF.tendsto_atBot_zero.comp (tendsto_atBot_add_const_right atBot a tendsto_id)

/-- Translating a distribution function preserves the distribution-function property, including
its limit `1` at `+∞`. -/
instance instIsDistributionFunction_translate (F : StieltjesFunction ℝ)
    [hF : IsDistributionFunction F] (a : ℝ) :
    IsDistributionFunction (F.translate a) where
  toIsDefectiveDistributionFunction := inferInstance
  tendsto_atTop_one := by
    change Tendsto (fun x : ℝ ↦ F.translate a x) atTop (𝓝 1)
    simpa only [translate_apply, Function.comp_def, id_eq] using
      hF.tendsto_atTop_one.comp (tendsto_atTop_add_const_right atTop a tendsto_id)

/-- For a distribution function `F` and any fixed `x`, the values `F (x + n)` tend to `1`
as the natural number `n` tends to infinity. -/
theorem tendsto_translate_natCast_one (F : StieltjesFunction ℝ)
    [hF : IsDistributionFunction F] (x : ℝ) :
    Tendsto (fun n : ℕ ↦ F.translate (n : ℝ) x) atTop (𝓝 1) := by
  have hshift : Tendsto (fun n : ℕ ↦ x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
  simpa only [translate_apply, Function.comp_def] using hF.tendsto_atTop_one.comp hshift

/-- For a distribution function `F` and any fixed `x`, the values `F (x - n)` tend to `0`
as the natural number `n` tends to infinity. -/
theorem tendsto_translate_neg_natCast_zero (F : StieltjesFunction ℝ)
    [hF : IsDistributionFunction F] (x : ℝ) :
    Tendsto (fun n : ℕ ↦ F.translate (-(n : ℝ)) x) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun n : ℕ ↦ x + -(n : ℝ)) atTop atBot := by
    simpa only [add_comm] using tendsto_atBot_add_const_right atTop x hneg
  simpa only [translate_apply, Function.comp_def] using
    hF.toIsDefectiveDistributionFunction.tendsto_atBot_zero.comp hshift

end StieltjesFunction
