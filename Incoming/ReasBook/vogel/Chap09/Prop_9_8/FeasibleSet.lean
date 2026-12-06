/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Duality.FeasibleSet

/-!
# Nonnegative feasible set

The feasible set for problem `(9.16)` is the Euclidean nonnegative orthant.
This module connects the source notation to the canonical feasible set and membership theorem.
-/

/- vogel | Chap09.Prop_9_8 | ComputationalMethodsInverseProblems_Vogel_2002.Chap09.Prop_9_8.FeasibleSet
The feasible set for problem `(9.16)` is the nonnegative orthant in
`EuclideanSpace ℝ (Fin n)`. -/
#check (_root_.dual_problem_feasible_set : (n : ℕ) → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.mem_dual_problem_feasible_set :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n)},
    f ∈ dual_problem_feasible_set n ↔ ∀ i : Fin n, 0 ≤ f i)

public section

noncomputable section

namespace NonnegativeOrthant

variable {n : ℕ}

/-- The feasible set for problem `(9.16)` is the nonnegative orthant in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def feasibleSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  _root_.dual_problem_feasible_set n

@[simp] theorem mem_feasibleSet
    {f : EuclideanSpace ℝ (Fin n)} :
    f ∈ feasibleSet n ↔ ∀ i : Fin n, 0 ≤ f i :=
  _root_.mem_dual_problem_feasible_set

end NonnegativeOrthant
