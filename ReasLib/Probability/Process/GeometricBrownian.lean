/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import ReasLib.Probability.Process.PathSpace
public import ReasLib.Probability.Process.StrongSolution

/-!
# Path formula for geometric Brownian motion

The diffusion and drift coefficients are linear in the state, with slopes `α`
and `β` respectively. The solution operator sends a continuous driver `w` and
initial state `x` to the continuous path `x * exp (α * w t + (β - α² / 2) * t)`.
At each horizon the output history is measurable in the initial state and driver
history. A driver starting at zero gives the initial value `x`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 26.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

/-- The time-independent linear diffusion coefficient `σ(t, x) = α x` of geometric Brownian
motion. -/
def geometricBrownianDiffusion (α : ℝ) (_ : NNReal) (x : ℝ) : ℝ :=
  α * x

-- The coefficient is constant in time and linear in the state variable.
/-- Evaluating the geometric Brownian diffusion coefficient gives `α x`. -/
theorem geometricBrownianDiffusion_apply (α : ℝ) (t : NNReal) (x : ℝ) :
    geometricBrownianDiffusion α t x = α * x :=
  rfl

/-- The time-independent linear drift coefficient `b(t, x) = β x` of geometric Brownian motion. -/
def geometricBrownianDrift (β : ℝ) (_ : NNReal) (x : ℝ) : ℝ :=
  β * x

-- The coefficient is constant in time and linear in the state variable.
/-- Evaluating the geometric Brownian drift coefficient gives `β x`. -/
theorem geometricBrownianDrift_apply (β : ℝ) (t : NNReal) (x : ℝ) :
    geometricBrownianDrift β t x = β * x :=
  rfl

-- The driver and the time inclusion are continuous, as are the arithmetic operations
-- and the exponential in the path formula.
/-- The geometric Brownian sample-path formula is continuous in time for every continuous
one-dimensional driver `w`. -/
theorem geometricBrownianStrongSolution_continuous
    (α β : ℝ) (x : Fin 1 → ℝ) (w : EuclideanPathSpace 1) :
    Continuous (fun (t : NNReal) (_ : Fin 1) ↦
      x 0 * Real.exp (α * w t 0 + (β - α ^ (2 : ℕ) / 2) * (t : ℝ))) := by
  have hw : Continuous fun t : NNReal ↦ w t (0 : Fin 1) :=
    (continuous_apply (0 : Fin 1)).comp w.continuous
  exact continuous_pi fun _ ↦
    continuous_const.mul <|
      Real.continuous_exp.comp <|
        (continuous_const.mul hw).add (continuous_const.mul continuous_subtype_val)

/-- The geometric Brownian exponential formula defines a one-dimensional pathwise operator.
At every time horizon it is jointly measurable from the initial-state Borel σ-algebra and
the driver history to the solution history. -/
def geometricBrownianStrongSolutionOperator (α β : ℝ) : StrongSolutionOperator 1 1 where
  toFun x w :=
    { toFun := fun t _ ↦ x 0 * Real.exp (α * w t 0 + (β - α ^ (2 : ℕ) / 2) * (t : ℝ))
      continuous_toFun := geometricBrownianStrongSolution_continuous α β x w }
  measurable_up_to t := by
    refine Measurable.of_comap_le ?_
    simp_rw [EuclideanPathSpace.prefixMeasurableSpace, generatedFiltrationSpace,
      MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
    refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    let mNoise := EuclideanPathSpace.prefixMeasurableSpace 1 t
    let mInput := MeasurableSpace.prod (inferInstance : MeasurableSpace (Fin 1 → ℝ)) mNoise
    rw [← measurable_iff_comap_le]
    refine Measurable.of_eval fun i ↦ ?_
    have hs_eval : Measurable[mNoise] (fun w : EuclideanPathSpace 1 ↦ w s) := by
      refine Measurable.of_comap_le ?_
      change MeasurableSpace.comap (fun w : EuclideanPathSpace 1 ↦ w s) inferInstance ≤
        generatedFiltrationSpace (fun r (w : EuclideanPathSpace 1) ↦ w r) t
      rw [generatedFiltrationSpace]
      exact le_iSup_of_le s <| le_iSup_of_le hs le_rfl
    have hx : Measurable[mInput] (fun xw : (Fin 1 → ℝ) × EuclideanPathSpace 1 ↦ xw.1 0) :=
      Measurable.eval measurable_fst
    have hw : Measurable[mInput] (fun xw : (Fin 1 → ℝ) × EuclideanPathSpace 1 ↦ xw.2 s 0) :=
      (Measurable.eval hs_eval).comp measurable_snd
    change Measurable[mInput, Real.measurableSpace]
      (fun xw : (Fin 1 → ℝ) × EuclideanPathSpace 1 ↦
        xw.1 0 * Real.exp (α * xw.2 s 0 + (β - α ^ (2 : ℕ) / 2) * (s : ℝ)))
    exact hx.fun_mul <| Real.measurable_exp.fun_comp <|
      (hw.const_mul α).fun_add (measurable_const (a := (β - α ^ (2 : ℕ) / 2) * (s : ℝ)))

/-- Evaluating the geometric Brownian pathwise operator gives the exponential formula in the
unique state coordinate. -/
theorem geometricBrownianStrongSolutionOperator_apply
    (α β : ℝ) (x : Fin 1 → ℝ) (w : EuclideanPathSpace 1) (t : NNReal) (i : Fin 1) :
    (geometricBrownianStrongSolutionOperator α β).toFun x w t i =
      x 0 * Real.exp (α * w t 0 + (β - α ^ (2 : ℕ) / 2) * (t : ℝ)) :=
  rfl

/-- Transporting the one-dimensional geometric Brownian operator along the singleton-coordinate
equivalences gives a real-valued solution path for a scalar initial state and scalar driver. -/
abbrev geometricBrownianSolutionPath
    (α β x : ℝ) (w : BrownianPathSpace) : BrownianPathSpace :=
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph
  let ePath := (Homeomorph.refl NNReal).continuousMapCongr e.symm
  ePath.symm ((geometricBrownianStrongSolutionOperator α β).toFun (e.symm x) (ePath w))

/-- Evaluating the scalar geometric Brownian solution path gives the closed-form exponential
formula at time `t`. -/
theorem geometricBrownianSolutionPath_apply
    (α β x : ℝ) (w : BrownianPathSpace) (t : NNReal) :
    geometricBrownianSolutionPath α β x w t =
      x * Real.exp (α * w t + (β - α ^ (2 : ℕ) / 2) * (t : ℝ)) := by
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph
  let ePath := (Homeomorph.refl NNReal).continuousMapCongr e.symm
  change (geometricBrownianStrongSolutionOperator α β).toFun (e.symm x) (ePath w) t 0 =
    e.symm x 0 * Real.exp (α * (ePath w) t 0 + (β - α ^ (2 : ℕ) / 2) * (t : ℝ))
  exact geometricBrownianStrongSolutionOperator_apply α β (e.symm x) (ePath w) t 0

-- At time zero with a driver starting at zero, the exponential factor is one.
/-- If the driving path starts at `0`, the scalar geometric Brownian solution path starts at
its initial value `x`. -/
theorem geometricBrownianSolutionPath_zero
    (α β x : ℝ) {w : BrownianPathSpace} (hw : w 0 = 0) :
    geometricBrownianSolutionPath α β x w 0 = x := by
  rw [geometricBrownianSolutionPath_apply]
  simp [hw]

end ProbabilityTheory

end

end
