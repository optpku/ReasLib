/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.FilterSeries
public import ReasLib.Analysis.InverseProblems.Nullspace

/-!
# The Tikhonov estimation objective

A family of reconstruction operators has the Tikhonov representation when
each operator agrees with the filter series for the corresponding singular
system and parameter. The estimation objective is the expected squared
reconstruction error at each sample size and parameter. The module defines
the nonnegative admissible parameter set and evaluates the objective along
a parameter sequence. It also defines the nullspace error floor as the
squared norm of the projection of the true input onto the forward
operator's kernel.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TikhonovEstimation

universe u v w

section Objective

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A reconstruction family `R n α` has the Tikhonov filter-series representation for
`K n` relative to its singular system `S n` at every index and real parameter. -/
abbrev IsTikhonovReconstructionFamily
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (R : ℕ → ℝ → F →L[ℝ] H) : Prop :=
  ∀ n α, (S n).HasTikhonovFilterRepresentation α (R n α)

/-- A reconstruction family has the Tikhonov representation exactly when each
reconstruction map has the pointwise filter-series representation relative to its singular system. -/
@[simp] theorem isTikhonovReconstructionFamily_iff
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (R : ℕ → ℝ → F →L[ℝ] H) :
    IsTikhonovReconstructionFamily K S R ↔
      ∀ n α, (S n).HasTikhonovFilterRepresentation α (R n α) :=
  Iff.rfl

/-- The admissible Tikhonov parameters form the nonnegative half-line at every sample size. -/
@[expose] def admissibleParameters : ℕ → Set ℝ :=
  fun _ ↦ Set.Ici 0

/-- A parameter is admissible at sample size `n` exactly when it is nonnegative. -/
@[simp] theorem mem_admissibleParameters (n : ℕ) (α : ℝ) :
    α ∈ admissibleParameters n ↔ 0 ≤ α :=
  Iff.rfl

/-- The expected squared estimation error at sample size `n` and parameter `α` uses
reconstruction map `R n α`, forward operator `K n`, and noise `η n` under measure `μ`. -/
@[expose] def expectedObjective
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) : ℕ → ℝ → ℝ :=
  fun n α ↦ FilterRegularization.expectedSqEstimationError μ (R n α) (K n) fTrue (η n)

omit [CompleteSpace H] [CompleteSpace F] in
/-- At `n` and `α`, the indexed objective equals the expected squared error for
`R n α`, `K n`, and `η n`. -/
@[simp] theorem expectedObjective_apply
    (μ : MeasureTheory.Measure Ω)
    (K : ℕ → H →L[ℝ] F)
    (R : ℕ → ℝ → F →L[ℝ] H)
    (fTrue : H) (η : ℕ → Ω → F) (n : ℕ) (α : ℝ) :
    expectedObjective μ K R fTrue η n α =
      FilterRegularization.expectedSqEstimationError μ (R n α) (K n) fTrue (η n) :=
  rfl

/-- Evaluate an `n`-indexed scalar objective family along a parameter family
`α`. -/
@[expose] def objectiveAlong
    (objective : ℕ → ℝ → ℝ) (α : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ objective n (α n)

/-- The objective along a parameter sequence evaluates the objective and the parameter
at the same index `n`. -/
@[simp] theorem objectiveAlong_apply
    (objective : ℕ → ℝ → ℝ) (α : ℕ → ℝ) (n : ℕ) :
    objectiveAlong objective α n = objective n (α n) :=
  rfl

end Objective

section Nullspace

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The nullspace error floor at sample size `n` is the squared norm of the orthogonal
projection of `fTrue` onto the kernel of `K n`. -/
@[expose] def nullspaceErrorFloor
    (K : ℕ → H →L[ℝ] F) (fTrue : H) : ℕ → ℝ :=
  fun n ↦ ‖FilterRegularization.nullspaceComponent (K n) fTrue‖ ^ 2

omit [CompleteSpace F] in
/-- At index `n`, the nullspace error floor equals the squared norm of the kernel projection. -/
@[simp] theorem nullspaceErrorFloor_apply
    (K : ℕ → H →L[ℝ] F) (fTrue : H) (n : ℕ) :
    nullspaceErrorFloor K fTrue n =
      ‖FilterRegularization.nullspaceComponent (K n) fTrue‖ ^ 2 :=
  rfl

end Nullspace

end TikhonovEstimation
