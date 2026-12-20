/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The compensated square of an Itô integral

The second-moment compensator integrates the square of the integrand over
`[0, t]) with respect to Lebesgue measure. Subtracting this compensator from the
square of the integral process defines its compensated square. The compensator
vanishes at time zero, and the compensated square starts at zero whenever the
integral process does.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

public section

namespace MeasureTheory

universe u

variable {Ω : Type u}

/-- The compensator `t ↦ ∫_0^t H_s^2 ds` attached to a real-valued process `H`. -/
@[expose] noncomputable def secondMomentCompensator (H : NNReal → Ω → ℝ) : NNReal → Ω → ℝ :=
  fun t ω ↦
    ∫ s in Set.Icc (0 : ℝ) (t : ℝ), (H s.toNNReal ω) ^ 2

/-- The compensated square process `M_t^2 - ∫_0^t H_s^2 ds`. -/
@[expose] noncomputable def brownianItoCompensatedSquareProcess
    (I H : NNReal → Ω → ℝ) : NNReal → Ω → ℝ :=
  fun t ω ↦ (I t ω) ^ 2 - secondMomentCompensator H t ω

/-- Evaluating the compensated square process gives `M_t^2 - ∫_0^t H_s^2 ds`. -/
theorem brownianItoCompensatedSquareProcess_apply
    (I H : NNReal → Ω → ℝ) (t : NNReal) (ω : Ω) :
    brownianItoCompensatedSquareProcess I H t ω =
      (I t ω) ^ 2 - secondMomentCompensator H t ω := rfl

/-- The explicit compensator starts from `0`. -/
theorem secondMomentCompensator_zero (H : NNReal → Ω → ℝ) :
    secondMomentCompensator H 0 = 0 := by
  funext ω
  simp [secondMomentCompensator]

/-- If `M 0 = 0`, then the compensated square process also starts from `0`. -/
lemma brownianItoCompensatedSquareProcess_zero
    {M H : NNReal → Ω → ℝ} (hM_zero : M 0 = 0) :
    brownianItoCompensatedSquareProcess M H 0 = 0 := by
  funext ω
  have hω : M 0 ω = 0 := congrFun hM_zero ω
  simp [brownianItoCompensatedSquareProcess, secondMomentCompensator_zero, hω]

end MeasureTheory
