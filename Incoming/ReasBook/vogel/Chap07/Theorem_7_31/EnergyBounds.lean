/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field
public import ReasLib.Analysis.InverseProblems.Tikhonov.EnergyBounds
import ReasLib.Analysis.SpecialFunctions.ShiftedReciprocal

/-!
# Spectral energy bounds for the expected L-curve

The finite spectral model and its flatness estimates identify the hypotheses
under which the two normalized energy profiles vanish.
-/

open Filter
open scoped Topology

#check _root_.TikhonovExpectedCurve.EnergyBounds.FiniteSpectralModel
#check _root_.TikhonovExpectedCurve.EnergyBounds.FiniteSpectralModel.solution_bounds
#check _root_.ShiftedReciprocal.hasDerivAt_const_div_add_sq
#check _root_.TikhonovExpectedCurve.EnergyBounds.FiniteSpectralModel.deriv_solution
#check _root_.TikhonovExpectedCurve.EnergyBounds.FiniteSpectralModel.neg_deriv_lower
#check _root_.TikhonovExpectedCurve.EnergyBounds.FlatnessRegime
#check _root_.TikhonovExpectedCurve.EnergyBounds.FlatnessRegime.inv_deriv_abs_le

/- vogel | Chap07.Theorem_7_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_31.EnergyBounds -/
#check (_root_.TikhonovExpectedCurve.EnergyBounds.profiles_tendsto_zero :
  ∀ {R S E : ℕ → ℝ → ℝ} {α : ℕ → ℝ},
    _root_.TikhonovExpectedCurve.EnergyBounds.FlatnessRegime R S E α →
    Tendsto (fun n ↦ E n (α n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ α n * S n (α n) / R n (α n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (S n (α n)) ^ 2 /
        (R n (α n) * deriv (S n) (α n))) atTop (𝓝 0))
