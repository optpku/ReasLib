/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.Iteration
public import ReasLib.Optimization.Algorithms.GradientDescent.Projected

/-!
# Gradient projection with conjugate-gradient refinement

An outer iteration first projects a gradient step for the objective. It then uses
the projected point as the starting point for a prescribed number of conjugate-gradient
steps on a quadratic model whose coefficients can depend on the projected point.
The two-stage recurrence characterizes the recursively generated sequence uniquely
for the given initial point and step schedules.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Section 9.4.2.
-/

public section

noncomputable section

namespace GPCG

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The projected-gradient stage point `f_v^GP` obtained from `f` using the map `P`,
objective `J`, and step size `σ`. -/
@[expose] def projectedStage
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  GradientProjection.update P J σ f

/-- The inner conjugate-gradient refinement started from the projected stage
`f_v^GP`, using the stagewise quadratic-model coefficients
`quadraticMatrix f_v^GP` and `linearTerm f_v^GP`. -/
@[expose] def cgRefinement
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (innerSteps : ℕ) (fGP : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  (ConjugateGradient.iterates (quadraticMatrix fGP) (linearTerm fGP) fGP innerSteps).solution

/-- One outer GPCG update first takes the projected-gradient stage point and
then applies the prescribed number of conjugate-gradient inner iterations. -/
@[expose] def update
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℝ) (innerSteps : ℕ) (f : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  let fGP := projectedStage P J σ f
  cgRefinement quadraticMatrix linearTerm innerSteps fGP

/-- The recursive GPCG iterates generated from the initial iterate `f₀` by the
projected-gradient stage and the inner conjugate-gradient refinement. -/
@[expose] def iterates
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n
  | 0 => f0
  | v + 1 =>
      update P J quadraticMatrix linearTerm (σ v) (innerSteps v)
        (iterates P J quadraticMatrix linearTerm σ innerSteps f0 v)

/-- The projected-gradient stage points attached to the canonical outer GPCG
iterate family. -/
@[expose] def projectedStages
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n := fun v ↦
      projectedStage P J (σ v)
        (iterates P J quadraticMatrix linearTerm σ innerSteps f0 v)

/-- `IsStep` records that `next` is obtained from `f` by one GPCG outer step:
first the projected-gradient stage with step size `σ`, then the prescribed
inner conjugate-gradient refinement. -/
@[expose] def IsStep
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℝ) (innerSteps : ℕ)
    (f next : EuclideanSpace ℝ n) : Prop :=
  let fGP := projectedStage P J σ f
  next = cgRefinement quadraticMatrix linearTerm innerSteps fGP

/-- `IsIterateSequence P J quadraticMatrix linearTerm σ innerSteps f₀ f` means
that `f` starts at `f₀` and every successive pair satisfies the
two-phase GPCG step relation. -/
@[expose] def IsIterateSequence
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n)
    (f : ℕ → EuclideanSpace ℝ n) : Prop :=
  f 0 = f0 ∧
    ∀ v : ℕ,
      IsStep P J quadraticMatrix linearTerm (σ v) (innerSteps v) (f v) (f (v + 1))

omit [DecidableEq n] in
/-- The first stage of a GPCG step is the gradient-projection update with map
`P`, objective `J`, and step size `σ`. -/
@[simp] theorem projectedStage_eq
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (σ : ℝ) (f : EuclideanSpace ℝ n) :
    projectedStage P J σ f = GradientProjection.update P J σ f := rfl

/-- One GPCG update refines the projected-gradient stage point by `innerSteps`
conjugate-gradient iterations. -/
@[simp] theorem update_eq
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℝ) (innerSteps : ℕ) (f : EuclideanSpace ℝ n) :
    update P J quadraticMatrix linearTerm σ innerSteps f =
      cgRefinement quadraticMatrix linearTerm innerSteps (projectedStage P J σ f) := rfl

/-- The zeroth GPCG iterate is the initial point `f0`. -/
@[simp] theorem iterates_zero
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n) :
    iterates P J quadraticMatrix linearTerm σ innerSteps f0 0 = f0 := rfl

/-- The successor GPCG iterate updates the current point using step size `σ v`
and inner iteration count `innerSteps v`. -/
@[simp] theorem iterates_succ
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n) (v : ℕ) :
    iterates P J quadraticMatrix linearTerm σ innerSteps f0 (v + 1) =
      update P J quadraticMatrix linearTerm (σ v) (innerSteps v)
        (iterates P J quadraticMatrix linearTerm σ innerSteps f0 v) := rfl

/-- At index `v`, the projected stage applies the gradient-projection update
with step size `σ v` to the current GPCG iterate. -/
@[simp] theorem projectedStages_apply
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n) (v : ℕ) :
    projectedStages P J quadraticMatrix linearTerm σ innerSteps f0 v =
      projectedStage P J (σ v)
        (iterates P J quadraticMatrix linearTerm σ innerSteps f0 v) := rfl

/-- The GPCG iterate at index `v + 1` is obtained by conjugate-gradient
refinement of the projected stage point at index `v`. -/
theorem iterates_succ_eq_cgRefinement
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n) (v : ℕ) :
    iterates P J quadraticMatrix linearTerm σ innerSteps f0 (v + 1) =
      cgRefinement quadraticMatrix linearTerm (innerSteps v)
        (projectedStages P J quadraticMatrix linearTerm σ innerSteps f0 v) := rfl

/-- A pair of points satisfies the GPCG step relation exactly when the second
point equals the conjugate-gradient refinement of the first projected stage. -/
theorem isStep_iff
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℝ) (innerSteps : ℕ)
    (f next : EuclideanSpace ℝ n) :
    IsStep P J quadraticMatrix linearTerm σ innerSteps f next ↔
      next =
        cgRefinement quadraticMatrix linearTerm innerSteps (projectedStage P J σ f) := by
  rfl

/-- A sequence is a valid GPCG trajectory exactly when it starts at `f0` and
every consecutive pair satisfies the step relation with the scheduled parameters. -/
theorem isIterateSequence_iff
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n)
    (f : ℕ → EuclideanSpace ℝ n) :
    IsIterateSequence P J quadraticMatrix linearTerm σ innerSteps f0 f ↔
      f 0 = f0 ∧
        ∀ v : ℕ,
          IsStep P J quadraticMatrix linearTerm (σ v) (innerSteps v) (f v) (f (v + 1)) := by
  rfl

/-- A sequence satisfies the initial condition and the two-phase GPCG
recurrence exactly when it equals the recursively generated iterate sequence. -/
theorem recurrence_iff_eq_iterates
    (P : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (J : EuclideanSpace ℝ n → ℝ)
    (quadraticMatrix : EuclideanSpace ℝ n → Matrix n n ℝ)
    (linearTerm : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ℕ → ℝ) (innerSteps : ℕ → ℕ)
    (f0 : EuclideanSpace ℝ n)
    (f : ℕ → EuclideanSpace ℝ n) :
    IsIterateSequence P J quadraticMatrix linearTerm σ innerSteps f0 f ↔
      f = iterates P J quadraticMatrix linearTerm σ innerSteps f0 := by
  constructor
  · rintro ⟨h0, hstep⟩
    funext v
    induction v with
    | zero =>
        exact h0
    | succ v hv =>
        have hnext :
            f (v + 1) =
              cgRefinement quadraticMatrix linearTerm (innerSteps v)
                (projectedStage P J (σ v) (f v)) := by
          exact
            (isStep_iff P J quadraticMatrix linearTerm (σ v) (innerSteps v)
              (f v) (f (v + 1))).1 (hstep v)
        calc
          f (v + 1) =
              cgRefinement quadraticMatrix linearTerm (innerSteps v)
                (projectedStage P J (σ v) (f v)) := hnext
          _ =
              cgRefinement quadraticMatrix linearTerm (innerSteps v)
                (projectedStage P J (σ v)
                  (iterates P J quadraticMatrix linearTerm σ innerSteps f0 v)) := by
                rw [hv]
          _ = iterates P J quadraticMatrix linearTerm σ innerSteps f0 (v + 1) := by
                rw [iterates_succ_eq_cgRefinement, projectedStages_apply]
  · intro hf
    constructor
    · simp [hf]
    · intro v
      simp [hf, isStep_iff]

end GPCG
