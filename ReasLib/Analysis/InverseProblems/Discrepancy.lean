/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.PredictiveRisk
public import ReasLib.Analysis.InverseProblems.InfluenceMatrix

/-!
# The discrete discrepancy principle

A regularization parameter satisfies the discrepancy principle when the
squared norm of its residual, divided by the number of data coordinates,
equals the noise variance. The residual can be computed from the influence
matrix or as the forward image of the regularized reconstruction minus the
observed data.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

@[expose] public section

noncomputable section

universe u v w

section DiscrepancyParameter

variable {n : Type u} [Fintype n]
variable {τ : Type w}

/-- A parameter satisfies the discrete discrepancy principle when the normalized
squared residual energy equals `σ ^ 2`. -/
def IsDiscrepancyParameter (rfamily : τ → EuclideanSpace ℝ n) (σ : ℝ) (a : τ) :
    Prop :=
  predictiveRisk (rfamily a) = σ ^ 2

/-- The defining characterization of `IsDiscrepancyParameter`. -/
@[simp] theorem IsDiscrepancyParameter_iff (rfamily : τ → EuclideanSpace ℝ n) (σ : ℝ)
    (a : τ) :
    IsDiscrepancyParameter rfamily σ a ↔ predictiveRisk (rfamily a) = σ ^ 2 := Iff.rfl

end DiscrepancyParameter

section DiscrepancyBridges

variable {n : Type u} [Fintype n] [DecidableEq n]
variable {τ : Type w}

/-- A parameter satisfies the discrete discrepancy principle for regularized
residuals exactly when their squared norm divided by the number of coordinates
equals `σ ^ 2`. -/
theorem IsDiscrepancyParameter_iff_regularizedResidual
    (Afamily : τ → Matrix n n ℝ) (σ : ℝ) (d : EuclideanSpace ℝ n) (a : τ) :
    IsDiscrepancyParameter (fun a ↦ regularizedResidual (Afamily a) d) σ a ↔
      ‖regularizedResidual (Afamily a) d‖ ^ 2 / (Fintype.card n : ℝ) = σ ^ 2 := by
  rw [IsDiscrepancyParameter_iff, predictiveRisk_def]

variable {m : Type v} [Fintype m] [DecidableEq m]

/-- For influence matrices, the discrete discrepancy principle is equivalent to
the normalized squared norm of the explicit residual
`K.toEuclideanLin (regularizedSolution (Rfamily a) d) - d` equaling `σ ^ 2`. -/
theorem IsDiscrepancyParameter_influenceMatrix_iff
    (K : Matrix n m ℝ) (Rfamily : τ → Matrix m n ℝ) (σ : ℝ)
    (d : EuclideanSpace ℝ n) (a : τ) :
    IsDiscrepancyParameter
        (fun a ↦ regularizedResidual (influenceMatrix K (Rfamily a)) d) σ a ↔
      ‖K.toEuclideanLin (regularizedSolution (Rfamily a) d) - d‖ ^ 2 /
          (Fintype.card n : ℝ) = σ ^ 2 := by
  rw [IsDiscrepancyParameter_iff_regularizedResidual,
    regularizedResidual_influenceMatrix]

end DiscrepancyBridges

end
