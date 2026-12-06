/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import ReasLib.Optimization.DFP.Polar.EqualAngleCycle

/-!
# Fixed polar recurrence and cycle

The equal-angle reference cycle and its feedback are expressed through the
shared polar DFP declarations.
-/

public section
noncomputable section

open scoped Matrix
open DFP.Polar DFP.Polar.RationalCycle DFP.Polar.EqualAngleCycle

/- Helper for `lem:fixed-cycle`: separation between the two roots of the fixed reference cycle. -/
#check (_root_.DFP.Polar.EqualAngleCycle.separation :
    ℝ → ℝ)

/- Helper for `lem:fixed-cycle`: the prescribed gain at the start of each two-step cycle. -/
#check (_root_.DFP.Polar.EqualAngleCycle.gain :
    ℝ → ℝ)

/- Helper for `eq:fixed-feedback`: the gain used by both the raw recurrence and its linearization. -/
#check (_root_.DFP.Polar.EqualAngleCycle.gain_formula :
    ∀ (γ : ℝ), gain γ = 3 / (4 * γ * Real.sqrt (1 - 2 / γ)))

/- Helper for `lem:fixed-cycle`: the positive distinct roots give a regular cycle for both unit angles. -/
#check (_root_.DFP.Polar.EqualAngleCycle.referenceDomain :
    ∀ {γ : ℝ}, 2 < γ → IsRegular 1 1 (separation γ))

/- Helper for `lem:fixed-cycle`: the rational reference family recovers the manuscript's
prescribed diagonal and its two explicit coefficients at every γ > 2. -/
#check (_root_.DFP.Polar.EqualAngleCycle.referenceCoefficients :
    ∀ {γ : ℝ}, 2 < γ → RationalCycle.gamma 1 1 (separation γ) = γ ∧
    lambdaEven 1 1 (separation γ) = (1 + separation γ) / 2 ∧
    lambdaOdd 1 1 (separation γ) = (1 - separation γ) / 2)

/- Helper for `lem:fixed-cycle`: at γ = 9/4 the cycle starts at the given even matrix,
passes through the given odd matrix, and has unit feedback. -/
#check (_root_.DFP.Polar.EqualAngleCycle.initialReferences :
    evenState 1 1 (separation (9/4)) = (9/4, 3/2, 2) ∧
    oddState 1 1 (separation (9/4)) = (9/4, 3/4, 5/4) ∧ gain (9/4) = 1)

/- Helper for `lem:fixed-cycle`: the two equal-angle limiting stages exchange the
reference states for every γ > 2. -/
#check (_root_.DFP.Polar.EqualAngleCycle.referenceStages :
    ∀ {γ : ℝ}, 2 < γ → Normalized.leadingStage 1 (evenState 1 1 (separation γ)) = oddState 1 1 (separation γ) ∧
    Normalized.leadingStage 1 (oddState 1 1 (separation γ)) = evenState 1 1 (separation γ))

/- dfp | Fixed polar recurrence and cycle | DFPWolfe.MP20251124.FixedCycle
Helper for `lem:fixed-cycle`: the actual two-step map with the fixed feedback has the
paper's restoring derivative in inverse index along the entire reference family. -/
#check (_root_.DFP.Polar.EqualAngleCycle.restoringDerivative :
    ∀ {γ : ℝ}, 2 < γ → HasDerivAt (fun s ↦ (Normalized.AngularScale.cycleMap (2/3) 1 1 gain
      0 s (evenState 1 1 (separation γ))).1) (-(4/3) * (γ - 9/4)) 0)

/- Helper for `lem:fixed-cycle`: the fixed feedback is analytic throughout the open cycle branch. -/
#check (_root_.DFP.Polar.EqualAngleCycle.gain_analyticAt :
    ∀ {γ : ℝ}, 2 < γ → AnalyticAt ℝ gain γ)

/- Helper for `lem:fixed-cycle`: joint analyticity in signed angular scale, inverse index,
and matrix entries at the manuscript's initial even state. -/
#check (_root_.DFP.Polar.EqualAngleCycle.map_analyticAt :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      Normalized.AngularScale.cycleMap (2/3) 1 1 gain z.1.1 z.1.2 z.2)
      ((0, 0), (9/4, 3/2, 2)))

/- Helper for `lem:fixed-cycle`: the transverse Jacobian of the fixed limiting return map. -/
#check (_root_.DFP.Polar.EqualAngleCycle.jacobian :
    Matrix (Fin 2) (Fin 2) ℝ)

/- Helper for `lem:fixed-cycle`: differentiation of both stages gives the specified
matrix in the even transverse coordinates. -/
#check (_root_.DFP.Polar.EqualAngleCycle.transverseDerivative :
    HasFDerivAt (FastContraction.leadingFast 1 (9/4) ∘ FastContraction.leadingFast 1 (9/4))
      (FastContraction.matrixOperator jacobian) ![3/2, 2])

/- Helper for `lem:fixed-cycle`: the product of the two stage Jacobians squares to zero. -/
#check (_root_.DFP.Polar.EqualAngleCycle.jacobian_sq_zero :
    jacobian * jacobian = 0)

/- Helper for `lem:fixed-cycle`: the reference derivative strictly contracts in the
Lyapunov norm defined by the paper's Gram matrix. -/
#check (_root_.DFP.Polar.EqualAngleCycle.referenceContraction :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
      Matrix.squareZeroLyapunovNorm jacobian ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) jacobian x) ≤
        k * Matrix.squareZeroLyapunovNorm jacobian x)

namespace DFPWolfe.MP20251124.FixedCycle

/-- The feedback gain used by the fixed raw recurrence. -/
abbrev gain : ℝ → ℝ := DFP.Polar.EqualAngleCycle.gain

/-- The fixed feedback gain has its prescribed square-root expression at every diagonal value. -/
theorem gain_formula (γ : ℝ) : gain γ = 3 / (4 * γ * Real.sqrt (1 - 2 / γ)) :=
  DFP.Polar.EqualAngleCycle.gain_formula γ

end DFPWolfe.MP20251124.FixedCycle
