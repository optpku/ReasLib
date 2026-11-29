module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Problems.BlackBox
public import ReasLib.Optimization.Problems.SmoothObjective

public section

open scoped Gradient

noncomputable section

namespace BlackBoxOptimizationProblemClass

/-- The smooth unconstrained black-box class on Euclidean space models lower-bounded
`C^{1,1}_L` objectives. Its first-order oracle returns the value and gradient at the query,
and it accepts a model, starting point and endpoint exactly when the endpoint is an
ε-solution relative to that starting point. -/
@[expose] def smoothUnconstrained (n : ℕ) (L : NNReal) (ε : ℝ) :
    BlackBoxOptimizationProblemClass
      (EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin n))
      ({ f : EuclideanSpace ℝ (Fin n) → ℝ // ReasLib.IsBoundedBelowSmooth f L } ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  model := { f : EuclideanSpace ℝ (Fin n) → ℝ // ReasLib.IsBoundedBelowSmooth f L }
  oracle := fun f x ↦ (f.1 x, ∇ f.1 x)
  stoppingCriterion := {state | let ⟨f, x0, xBar⟩ := state
    ReasLib.IsEpsilonSolution f.1 x0 ε xBar}

/-- The smooth unconstrained black-box stopping criterion accepts a state exactly when
its endpoint is an ε-solution for the model objective relative to its starting point. -/
@[simp] theorem smoothUnconstrained_stops_iff {n : ℕ} {L : NNReal} {ε : ℝ}
    (f : { f : EuclideanSpace ℝ (Fin n) → ℝ // ReasLib.IsBoundedBelowSmooth f L })
    (x0 xBar : EuclideanSpace ℝ (Fin n)) :
    (f, x0, xBar) ∈ (smoothUnconstrained n L ε).stoppingCriterion ↔
      ReasLib.IsEpsilonSolution f.1 x0 ε xBar :=
  Iff.rfl

/-- The smooth unconstrained class oracle returns the model objective's value and gradient
at the query point. -/
@[simp] theorem smoothUnconstrained_oracle_apply {n : ℕ} {L : NNReal} {ε : ℝ}
    (f : { f : EuclideanSpace ℝ (Fin n) → ℝ // ReasLib.IsBoundedBelowSmooth f L })
    (x : EuclideanSpace ℝ (Fin n)) :
    (smoothUnconstrained n L ε).oracle f x = (f.1 x, ∇ f.1 x) :=
  rfl

end BlackBoxOptimizationProblemClass

end
