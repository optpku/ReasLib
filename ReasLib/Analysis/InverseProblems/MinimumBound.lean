/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Pseudoinverse
public import ReasLib.Analysis.InverseProblems.InfluenceMatrix
public import Mathlib.Order.Filter.Extr

/-!
# The minimum-bound parameter criterion

For a square forward matrix `K`, the criterion pairs the residual with its
image under the pseudoinverse of the cardinality-scaled Gram matrix. It
normalizes the resulting quadratic form by the dimension and adds the
penalty `γ σ² / α`. The module characterizes minimizers over positive
regularization parameters and gives the objective in terms of the
influence matrix for a family of regularized residuals.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

@[expose] public section

noncomputable section

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The fixed-residual minimum-bound value pairs the residual with its image under the
pseudoinverse of the cardinality-scaled Gram operator. It divides that pairing by the
index cardinality and adds the penalty `γ * σ ^ 2 / α`. -/
def MinimumBound.value (K : Matrix n n ℝ) (r : EuclideanSpace ℝ n) (γ σ α : ℝ) : ℝ :=
  dotProduct r.ofLp
      (ContinuousLinearMap.pseudoInverse
        (LinearMap.toContinuousLinearMap
          (((Fintype.card n : ℝ) • (K.transpose * K)).toEuclideanLin)) r).ofLp /
      (Fintype.card n : ℝ) +
    γ * σ ^ 2 / α

/-- The minimum-bound value at a fixed residual is the normalized quadratic
pseudoinverse term plus the regularization penalty. -/
@[simp] theorem MinimumBound.value_def
    (K : Matrix n n ℝ) (r : EuclideanSpace ℝ n) (γ σ α : ℝ) :
    MinimumBound.value K r γ σ α =
      dotProduct r.ofLp
          (ContinuousLinearMap.pseudoInverse
            (LinearMap.toContinuousLinearMap
              (((Fintype.card n : ℝ) • (K.transpose * K)).toEuclideanLin)) r).ofLp /
          (Fintype.card n : ℝ) +
        γ * σ ^ 2 / α := rfl

/-- The minimum-bound objective for a family of regularized residuals evaluates the
fixed-residual value at the residual corresponding to each parameter. -/
def minimumBound (K : Matrix n n ℝ) (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ : ℝ) :
    ℝ → ℝ :=
  fun α ↦ MinimumBound.value K (rfamily α) γ σ α

/-- Evaluating the minimum-bound objective at `α` uses the fixed-residual value
for `rfamily α` with penalty parameter `α`. -/
@[simp] theorem MinimumBound.objective_apply (K : Matrix n n ℝ)
    (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ α : ℝ) :
    minimumBound K rfamily γ σ α = MinimumBound.value K (rfamily α) γ σ α := rfl

/-- Evaluating the minimum-bound objective gives the explicit quadratic pseudoinverse
formula for the residual at the chosen regularization parameter. -/
theorem MinimumBound.objective_eq_dotProduct_pseudoInverse_add_penalty
    (K : Matrix n n ℝ) (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ α : ℝ) :
    minimumBound K rfamily γ σ α =
      dotProduct (rfamily α).ofLp
          (ContinuousLinearMap.pseudoInverse
            (LinearMap.toContinuousLinearMap
              (((Fintype.card n : ℝ) • (K.transpose * K)).toEuclideanLin))
            (rfamily α)).ofLp /
          (Fintype.card n : ℝ) +
        γ * σ ^ 2 / α := rfl

/-- A minimum-bound parameter is a positive parameter that minimizes the minimum-bound
objective over all positive regularization parameters. -/
def IsMinimumBoundParameter (K : Matrix n n ℝ) (rfamily : ℝ → EuclideanSpace ℝ n)
    (γ σ : ℝ) (α : ℝ) : Prop :=
  α ∈ Set.Ioi (0 : ℝ) ∧ IsMinOn (minimumBound K rfamily γ σ) (Set.Ioi (0 : ℝ)) α

/-- The minimum-bound parameter condition is membership in the positive reals together
with minimization of the objective on that set. -/
@[simp] theorem IsMinimumBoundParameter_iff (K : Matrix n n ℝ)
    (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ α : ℝ) :
    IsMinimumBoundParameter K rfamily γ σ α ↔
      α ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (minimumBound K rfamily γ σ) (Set.Ioi (0 : ℝ)) α := Iff.rfl

/-- A minimum-bound parameter is an admissible positive regularization parameter. -/
theorem IsMinimumBoundParameter.pos (K : Matrix n n ℝ)
    (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ α : ℝ)
    (hα : IsMinimumBoundParameter K rfamily γ σ α) : 0 < α :=
  hα.1

/-- A minimum-bound parameter minimizes the objective over the positive regularization
parameters. -/
theorem IsMinimumBoundParameter.isMinOn (K : Matrix n n ℝ)
    (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ α : ℝ)
    (hα : IsMinimumBoundParameter K rfamily γ σ α) :
    IsMinOn (minimumBound K rfamily γ σ) (Set.Ioi (0 : ℝ)) α :=
  hα.2

/-- At a minimum-bound parameter `α`, the objective value is at most its value
at every positive comparison parameter `β`. -/
theorem IsMinimumBoundParameter.objective_le
    {K : Matrix n n ℝ} {rfamily : ℝ → EuclideanSpace ℝ n} {γ σ α : ℝ}
    (hα : IsMinimumBoundParameter K rfamily γ σ α)
    (β : ℝ) (hβ : 0 < β) :
    minimumBound K rfamily γ σ α ≤ minimumBound K rfamily γ σ β :=
  (isMinOn_iff.mp (IsMinimumBoundParameter.isMinOn K rfamily γ σ α hα)) β hβ

/-- A parameter satisfies the minimum-bound criterion exactly when it is positive and
minimizes the pointwise fixed-residual value over positive regularization parameters. -/
theorem MinimumBound.isMinimizer_iff_isMinOn_value
    (K : Matrix n n ℝ) (rfamily : ℝ → EuclideanSpace ℝ n) (γ σ α : ℝ) :
    IsMinimumBoundParameter K rfamily γ σ α ↔
      α ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (fun a ↦ MinimumBound.value K (rfamily a) γ σ a) (Set.Ioi (0 : ℝ)) α := Iff.rfl

/-- For a family of influence matrices, the minimum-bound objective uses the signed
residual given by the forward prediction of the regularized solution minus the data. -/
theorem MinimumBound.objective_influenceMatrix_eq
    (K : Matrix n n ℝ) (Rfamily : ℝ → Matrix n n ℝ)
    (γ σ : ℝ) (d : EuclideanSpace ℝ n) (α : ℝ) :
    minimumBound K (fun a ↦ regularizedResidual (influenceMatrix K (Rfamily a)) d) γ σ α =
      MinimumBound.value K (K.toEuclideanLin (regularizedSolution (Rfamily α) d) - d) γ σ α := by
  rw [MinimumBound.objective_apply, regularizedResidual_influenceMatrix]

end
