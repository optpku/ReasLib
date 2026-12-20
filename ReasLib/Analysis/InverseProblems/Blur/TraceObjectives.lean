/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Blur.Deblurring
public import ReasLib.Analysis.InverseProblems.GCV
public import ReasLib.Analysis.InverseProblems.UPRE

/-!
# Trace-based parameter selection for image deblurring

The unbiased predictive risk estimator (UPRE) adds a correction involving the
trace of the Tikhonov influence matrix to the normalized squared residual.
Generalized cross-validation (GCV) divides that residual quantity by the
squared normalized trace of the identity minus the influence matrix.

Both objectives accept parameter-dependent trace estimates. Using the exact
traces recovers the exact objectives and gives the same minimizers on the
parameter set.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Blur2D

/-- The exact trace family `α ↦ trace A_α` for the discrete Tikhonov
image-deblurring influence matrices. -/
def influenceTrace {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    : ℝ → ℝ :=
  fun α ↦ Matrix.trace (tikhonovInfluence psf α)

/-- The exact complement-trace family `α ↦ trace (1 - A_α)` for the discrete
Tikhonov image-deblurring influence matrices. -/
def complementTrace {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    : ℝ → ℝ :=
  fun α ↦ Matrix.trace (1 - tikhonovInfluence psf α)

/-- The UPRE objective for discrete Tikhonov image deblurring with the exact
influence trace replaced by the supplied trace-estimate family. -/
def estimatedUPRE {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    ℝ → ℝ :=
  UPRE.objectiveWithTraceEstimate (tikhonovResidual psf dObs) traceEstimate σ

/-- The GCV objective for discrete Tikhonov image deblurring with the exact
complement trace in the denominator replaced by the supplied trace-estimate family. -/
def estimatedGCV {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    ℝ → ℝ :=
  gcvWithTraceEstimate (tikhonovResidual psf dObs) traceEstimate

/-- A parameter is an estimated image-deblurring UPRE parameter when it
minimizes the estimated objective on `Set.univ`. -/
def IsEstimatedUPREMinimizer {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) : Prop :=
  IsMinOn (estimatedUPRE psf traceEstimate σ dObs) Set.univ α

/-- A parameter is an estimated image-deblurring GCV parameter when it
minimizes the estimated objective on `Set.univ`. -/
def IsEstimatedGCVMinimizer {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) : Prop :=
  IsMinOn (estimatedGCV psf traceEstimate dObs) Set.univ α

/-- At parameter `α`, the influence trace is the trace of the Tikhonov influence matrix. -/
@[simp] theorem influenceTrace_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (α : ℝ) :
    influenceTrace psf α =
      Matrix.trace (tikhonovInfluence psf α) := by
  simp [influenceTrace]

/-- At parameter `α`, the complement trace is the trace of the identity minus the
Tikhonov influence matrix. -/
@[simp] theorem complementTrace_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (α : ℝ) :
    complementTrace psf α =
      Matrix.trace (1 - tikhonovInfluence psf α) := by
  simp [complementTrace]

/-- An estimated image-deblurring UPRE minimizer minimizes the supplied
trace-estimated objective over all real parameters. -/
@[simp] theorem isEstimatedUPREMinimizer_iff {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) :
    IsEstimatedUPREMinimizer psf traceEstimate σ dObs α ↔
      IsMinOn (estimatedUPRE psf traceEstimate σ dObs) Set.univ α := Iff.rfl

/-- An estimated image-deblurring GCV minimizer minimizes the supplied
trace-estimated objective over all real parameters. -/
@[simp] theorem isEstimatedGCVMinimizer_iff {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) :
    IsEstimatedGCVMinimizer psf traceEstimate dObs α ↔
      IsMinOn (estimatedGCV psf traceEstimate dObs) Set.univ α := Iff.rfl

/-- At parameter `α`, estimated UPRE adds the supplied influence-trace correction
to the predictive risk of the deblurring residual and subtracts `σ ^ 2`. -/
@[simp] theorem estimatedUPRE_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ α : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    estimatedUPRE psf traceEstimate σ dObs α =
      predictiveRisk (tikhonovResidual psf dObs α) +
        (2 * σ ^ 2 / (Fintype.card (Fin n_x × Fin n_y) : ℝ)) *
          traceEstimate α - σ ^ 2 := by
  simp [estimatedUPRE]

/-- At parameter `α`, estimated GCV divides the predictive risk of the deblurring
residual by the square of the supplied complement trace normalized by the grid size. -/
@[simp] theorem estimatedGCV_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (α : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    estimatedGCV psf traceEstimate dObs α =
      predictiveRisk (tikhonovResidual psf dObs α) /
        ((traceEstimate α / (Fintype.card (Fin n_x × Fin n_y) : ℝ)) ^ 2) := by
  simp [estimatedGCV]

/-- If the estimated trace equals the exact influence-matrix trace at `α`, then
the estimated image-deblurring UPRE value agrees with the exact computation. -/
theorem estimatedUPRE_eq_upre_of_trace {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ α : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (hTrace : traceEstimate α = influenceTrace psf α) :
    estimatedUPRE psf traceEstimate σ dObs α =
      UPRE.objective (tikhonovInfluence psf) σ (vectorize dObs) α := by
  rw [estimatedUPRE_apply, hTrace, influenceTrace_apply]
  rw [UPRE.objective_apply, UPRE.value_def, regularizedResidual_tikhonovInfluence]

/-- If the estimated complement trace equals the exact denominator trace at
`α`, then the estimated image-deblurring GCV value agrees with the exact
computation. -/
theorem estimatedGCV_eq_gcv_of_trace {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (α : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (hTrace : traceEstimate α = complementTrace psf α) :
    estimatedGCV psf traceEstimate dObs α =
      gcv (tikhonovInfluence psf) (vectorize dObs) α := by
  rw [estimatedGCV_apply, hTrace, complementTrace_apply]
  rw [gcv_eq_gcvValue, gcvValue_def, regularizedResidual_tikhonovInfluence]

/-- If the estimated trace family agrees with the exact influence-matrix trace,
then the estimated image-deblurring UPRE objective is the exact objective. -/
theorem estimatedUPRE_eq_upre {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (hTrace : ∀ α, traceEstimate α = influenceTrace psf α) :
    estimatedUPRE psf traceEstimate σ dObs =
      UPRE.objective (tikhonovInfluence psf) σ (vectorize dObs) := by
  funext α
  exact estimatedUPRE_eq_upre_of_trace psf traceEstimate σ α dObs (hTrace α)

/-- Supplying the exact influence trace to the estimated image-deblurring UPRE
objective recovers the exact UPRE objective. -/
theorem estimatedUPRE_exactTrace_eq_upre {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    estimatedUPRE psf (influenceTrace psf) σ dObs =
      UPRE.objective (tikhonovInfluence psf) σ (vectorize dObs) := by
  -- With the exact trace family, the generic comparison theorem specializes immediately.
  exact estimatedUPRE_eq_upre psf (influenceTrace psf) σ dObs
    (fun α ↦ rfl)

/-- If the estimated complement-trace family agrees with the exact denominator
trace family, then the estimated image-deblurring GCV objective is the exact
objective. -/
theorem estimatedGCV_eq_gcv {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (hTrace : ∀ α, traceEstimate α = complementTrace psf α) :
    estimatedGCV psf traceEstimate dObs =
      gcv (tikhonovInfluence psf) (vectorize dObs) := by
  funext α
  exact estimatedGCV_eq_gcv_of_trace psf traceEstimate α dObs (hTrace α)

/-- Supplying the exact complement trace to the estimated image-deblurring GCV
objective recovers the exact GCV objective. -/
theorem estimatedGCV_exactTrace_eq_gcv {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    estimatedGCV psf (complementTrace psf) dObs =
      gcv (tikhonovInfluence psf) (vectorize dObs) := by
  -- The exact complement-trace family is precisely the denominator trace needed by `gcv`.
  exact estimatedGCV_eq_gcv psf (complementTrace psf) dObs
    (fun α ↦ rfl)

/-- Exact image-deblurring UPRE uses the predictive risk of the deblurring residual
and the trace of the Tikhonov influence matrix. -/
theorem upre_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (σ α : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    UPRE.objective (tikhonovInfluence psf) σ (vectorize dObs) α =
      predictiveRisk (tikhonovResidual psf dObs α) +
        (2 * σ ^ 2 / (Fintype.card (Fin n_x × Fin n_y) : ℝ)) *
          Matrix.trace (tikhonovInfluence psf α) - σ ^ 2 := by
  rw [UPRE.objective_apply, UPRE.value_def, regularizedResidual_tikhonovInfluence]

/-- Exact image-deblurring GCV divides the predictive risk of the deblurring residual
by the square of the normalized trace of the identity minus the Tikhonov influence matrix. -/
theorem gcv_apply {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (α : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    gcv (tikhonovInfluence psf) (vectorize dObs) α =
      predictiveRisk (tikhonovResidual psf dObs α) /
        ((Matrix.trace
              (1 - tikhonovInfluence psf α) /
            (Fintype.card (Fin n_x × Fin n_y) : ℝ)) ^ 2) := by
  rw [gcv_eq_gcvValue, gcvValue_def, regularizedResidual_tikhonovInfluence]

/-- An exact image-deblurring UPRE minimizer minimizes the explicit residual and
influence-trace formula over all real parameters. -/
@[simp] theorem isUPREMinimizer_iff {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) :
    UPRE.IsMinimizer (tikhonovInfluence psf) σ (vectorize dObs) α ↔
      IsMinOn
        (fun β ↦
          predictiveRisk (tikhonovResidual psf dObs β) +
            (2 * σ ^ 2 / (Fintype.card (Fin n_x × Fin n_y) : ℝ)) *
              Matrix.trace (tikhonovInfluence psf β) - σ ^ 2)
        Set.univ α := by
  rw [UPRE.isMinimizer_iff]
  let F : ℝ → ℝ := fun β ↦
    predictiveRisk (tikhonovResidual psf dObs β) +
      (2 * σ ^ 2 / (Fintype.card (Fin n_x × Fin n_y) : ℝ)) *
        Matrix.trace (tikhonovInfluence psf β) - σ ^ 2
  have hF : UPRE.objective (tikhonovInfluence psf) σ (vectorize dObs) = F := by
    funext β
    exact upre_apply psf σ β dObs
  rw [hF]

/-- An exact image-deblurring GCV minimizer minimizes the explicit residual and
normalized complement-trace formula over all real parameters. -/
@[simp] theorem isGCVMinimizer_iff {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ) :
    IsGCVParameter (tikhonovInfluence psf) (vectorize dObs) α ↔
      IsMinOn
        (fun β ↦
          predictiveRisk (tikhonovResidual psf dObs β) /
            ((Matrix.trace
                  (1 - tikhonovInfluence psf β) /
                (Fintype.card (Fin n_x × Fin n_y) : ℝ)) ^ 2))
        Set.univ α := by
  rw [IsGCVParameter_iff]
  let F : ℝ → ℝ := fun β ↦
    predictiveRisk (tikhonovResidual psf dObs β) /
      ((Matrix.trace
            (1 - tikhonovInfluence psf β) /
          (Fintype.card (Fin n_x × Fin n_y) : ℝ)) ^ 2)
  have hF : gcv (tikhonovInfluence psf) (vectorize dObs) = F := by
    funext β
    exact gcv_apply psf β dObs
  rw [hF]

/-- If the estimated trace family agrees with the exact influence-matrix trace,
then the estimated UPRE minimizers are exactly the exact UPRE minimizers. -/
theorem isEstimatedUPREMinimizer_iff_exact {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ)
    (hTrace : ∀ β, traceEstimate β = influenceTrace psf β) :
    IsEstimatedUPREMinimizer psf traceEstimate σ dObs α ↔
      UPRE.IsMinimizer (tikhonovInfluence psf) σ (vectorize dObs) α := by
  rw [isEstimatedUPREMinimizer_iff, UPRE.isMinimizer_iff,
    estimatedUPRE_eq_upre psf traceEstimate σ dObs hTrace]

/-- If the estimated complement-trace family agrees with the exact denominator
trace family, then the estimated GCV minimizers are exactly the exact GCV
minimizers. -/
theorem isEstimatedGCVMinimizer_iff_exact {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (traceEstimate : ℝ → ℝ)
    (dObs : Matrix (Fin n_x) (Fin n_y) ℝ)
    (α : ℝ)
    (hTrace : ∀ β, traceEstimate β = complementTrace psf β) :
    IsEstimatedGCVMinimizer psf traceEstimate dObs α ↔
      IsGCVParameter (tikhonovInfluence psf) (vectorize dObs) α := by
  rw [isEstimatedGCVMinimizer_iff, IsGCVParameter_iff,
    estimatedGCV_eq_gcv psf traceEstimate dObs hTrace]

/-- For discrete Tikhonov image deblurring, using the exact influence trace in
estimated UPRE and the exact complement trace in estimated GCV recovers both
exact objective functions. -/
theorem exactTrace_objectives
    {n_x n_y : ℕ}
    (psf : Fin n_x → Fin n_x → Fin n_y → Fin n_y → ℝ)
    (σ : ℝ) (dObs : Matrix (Fin n_x) (Fin n_y) ℝ) :
    estimatedUPRE psf (influenceTrace psf) σ dObs =
        UPRE.objective (tikhonovInfluence psf) σ (vectorize dObs) ∧
      estimatedGCV psf (complementTrace psf) dObs =
        gcv (tikhonovInfluence psf) (vectorize dObs) := by
  constructor
  · -- The exact influence trace specializes the estimated UPRE to the canonical exact one.
    exact estimatedUPRE_exactTrace_eq_upre psf σ dObs
  · -- The exact complement trace specializes the estimated GCV to the canonical exact one.
    exact estimatedGCV_exactTrace_eq_gcv psf dObs

end Blur2D
