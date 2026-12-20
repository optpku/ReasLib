/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming
public import ReasLib.Optimization.Problems.MatrixFactorization
public import ReasLib.Set.Indicator

/-!
# Sparse nonnegative matrix factorization

The hard-constrained objective is the Frobenius loss on nonnegative factors
whose counts of nonzero entries meet separate budgets. In the penalized
objective, the loss is augmented by a weighted count for each factor.
Both objectives use extended-real indicators to enforce nonnegativity.
-/

public section

universe u v w

namespace NMF

variable {rows : Type u} {rank : Type v} {cols : Type w}
variable [Fintype rows] [Fintype rank] [Fintype cols]

/-- The constrained sparse NMF objective is the Frobenius loss on nonnegative factor pairs
within their respective sparsity budgets, and `⊤` elsewhere. -/
@[expose] noncomputable def constrainedObjective (data : Matrix rows cols ℝ)
    (leftBudget rightBudget : ℝ) (factors : Matrix rows rank ℝ × Matrix rank cols ℝ) : WithTop ℝ :=
  let leftFeasible : Set (Matrix rows rank ℝ) := (Set.Ici (0 : ℝ)).matrix ∩
    {left | (hammingNorm (fun entry : rows × rank ↦ left entry.1 entry.2) : ℝ) ≤ leftBudget}
  let rightFeasible : Set (Matrix rank cols ℝ) := (Set.Ici (0 : ℝ)).matrix ∩
    {right | (hammingNorm (fun entry : rank × cols ↦ right entry.1 entry.2) : ℝ) ≤ rightBudget}
  leftFeasible.indicatorTop factors.1 + rightFeasible.indicatorTop factors.2 +
    (loss data factors.1 factors.2 : WithTop ℝ)

/-- The constrained objective adds the two factor feasibility indicators to the loss. -/
theorem constrainedObjective_apply (data : Matrix rows cols ℝ) (leftBudget rightBudget : ℝ)
    (left : Matrix rows rank ℝ) (right : Matrix rank cols ℝ) :
    let leftFeasible : Set (Matrix rows rank ℝ) := (Set.Ici (0 : ℝ)).matrix ∩
      {mat | (hammingNorm (fun entry : rows × rank ↦ mat entry.1 entry.2) : ℝ) ≤ leftBudget}
    let rightFeasible : Set (Matrix rank cols ℝ) := (Set.Ici (0 : ℝ)).matrix ∩
      {mat | (hammingNorm (fun entry : rank × cols ↦ mat entry.1 entry.2) : ℝ) ≤ rightBudget}
    constrainedObjective data leftBudget rightBudget (left, right) =
      leftFeasible.indicatorTop left + rightFeasible.indicatorTop right +
        (loss data left right : WithTop ℝ) := by
  -- Reducing the pair projections exposes the two feasibility indicators and the loss.
  rfl

/-- The penalized sparse NMF objective adds weighted nonzero-entry counts to the Frobenius
loss and is `⊤` when either factor has a negative entry. -/
@[expose] noncomputable def penalizedObjective (data : Matrix rows cols ℝ)
    (leftWeight rightWeight : ℝ) (factors : Matrix rows rank ℝ × Matrix rank cols ℝ) : WithTop ℝ :=
  let leftCount : ℝ := hammingNorm (fun entry : rows × rank ↦ factors.1 entry.1 entry.2)
  let rightCount : ℝ := hammingNorm (fun entry : rank × cols ↦ factors.2 entry.1 entry.2)
  let leftCone : Set (Matrix rows rank ℝ) := (Set.Ici (0 : ℝ)).matrix
  let rightCone : Set (Matrix rank cols ℝ) := (Set.Ici (0 : ℝ)).matrix
  ((leftWeight * leftCount + rightWeight * rightCount + loss data factors.1 factors.2 : ℝ) :
    WithTop ℝ) + leftCone.indicatorTop factors.1 + rightCone.indicatorTop factors.2

/-- The penalized objective adds the two nonnegativity indicators to its real-valued sum
of weighted counts and loss. -/
theorem penalizedObjective_apply (data : Matrix rows cols ℝ) (leftWeight rightWeight : ℝ)
    (left : Matrix rows rank ℝ) (right : Matrix rank cols ℝ) :
    let leftCount : ℝ := hammingNorm (fun entry : rows × rank ↦ left entry.1 entry.2)
    let rightCount : ℝ := hammingNorm (fun entry : rank × cols ↦ right entry.1 entry.2)
    let leftCone : Set (Matrix rows rank ℝ) := (Set.Ici (0 : ℝ)).matrix
    let rightCone : Set (Matrix rank cols ℝ) := (Set.Ici (0 : ℝ)).matrix
    penalizedObjective data leftWeight rightWeight (left, right) =
      ((leftWeight * leftCount + rightWeight * rightCount + loss data left right : ℝ) : WithTop ℝ) +
        leftCone.indicatorTop left + rightCone.indicatorTop right := by
  -- Reducing the pair projections computes the counts and both cone indicators.
  rfl

end NMF
