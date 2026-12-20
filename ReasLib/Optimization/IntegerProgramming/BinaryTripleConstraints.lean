/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.EnumerationTree
public import ReasLib.Optimization.IntegerProgramming.ZeroOne

/-!
# A branching tree for binary triple constraints

The binary feasible set requires the sum of any three distinct coordinates
to be at most two, and the objective counts the ones. The prescribed
enumeration tree continues along the zero branch while at least three
variables remain free. Its one branch is a leaf representing the orbital
fixing of the other unfixed variables to zero.

The subtree recursion gives an exact count of `2 * n - 3` nodes for
dimensions `n ≥ 3`.
-/

open scoped BigOperators

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming.BinaryTripleConstraints

/-- The binary feasible set in dimension `n`, with `x i + x j + x k ≤ 2` for every
strictly increasing triple of indices. -/
def feasibleSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | is_zero_one_vector x ∧
    ∀ ⦃i j k : Fin n⦄, i < j → j < k → x i + x j + x k ≤ 2}

/-- A vector is feasible exactly when it is binary and satisfies every increasing-triple
inequality. -/
theorem mem_feasibleSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ feasibleSet n ↔
      is_zero_one_vector x ∧
        ∀ ⦃i j k : Fin n⦄, i < j → j < k → x i + x j + x k ≤ 2 :=
  Iff.rfl

/-- The unit-weight objective is the sum of all coordinates of the vector. -/
def objective {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j

/-- Labels for the prescribed branch-and-bound enumeration of the binary triple-constraint
formulation. The index counts the variables already fixed to zero along the left spine. -/
inductive Node where
  /-- The left-spine node after fixing the first `m` variables to zero. -/
  | spine (m : ℕ)
  /-- The right child where the next variable, at zero-based index `m`, is fixed to one
  and orbital fixing sets every other still-unfixed variable to zero. -/
  | rightLeaf (m : ℕ)

/-- The subtree after `m` successive left branches. With at most two unfixed variables the
relaxation is integral and the subtree is a leaf. Otherwise the left child adds one zero
fixing, and the right child is fathomed after orbital fixing. -/
def subtree (m : ℕ) : ℕ → EnumerationTree Node
  | 0 => .leaf (.spine m)
  | 1 => .leaf (.spine m)
  | 2 => .leaf (.spine m)
  | k + 3 => .branch (.spine m) (subtree (m + 1) (k + 2)) (.leaf (.rightLeaf m))

/-- The complete prescribed enumeration for the binary triple-constraint maximization
problem starts with all `n` variables unfixed. Isomorphism pruning and orbital fixing give a
left spine with a fathomed right child at each branch. -/
def tree (n : ℕ) : EnumerationTree Node :=
  subtree 0 n

/-- With at most two unfixed variables the subtree is a leaf at the current left-spine node. -/
theorem subtree_eq_leaf (m remaining : ℕ) (hremaining : remaining ≤ 2) :
    subtree m remaining = .leaf (.spine m) := by
  cases remaining with
  | zero => rfl
  | succ remaining =>
      cases remaining with
      | zero => rfl
      | succ remaining =>
          cases remaining with
          | zero => rfl
          | succ remaining => omega

/-- With `k + 3` unfixed variables, the subtree branches at the current left-spine node,
continues with one additional zero fixing on the left, and has a fathomed right leaf. -/
theorem subtree_eq_branch (m k : ℕ) :
    subtree m (k + 3) =
      .branch (.spine m) (subtree (m + 1) (k + 2)) (.leaf (.rightLeaf m)) :=
  rfl

/-- Every subtree is rooted at the left-spine label for its prefix of zero fixings. -/
theorem subtree_rootLabel (m remaining : ℕ) :
    (subtree m remaining).rootLabel = .spine m := by
  cases remaining with
  | zero => rfl
  | succ remaining =>
      cases remaining with
      | zero => rfl
      | succ remaining =>
          cases remaining with
          | zero => rfl
          | succ k => rfl

/-- A subtree with `k + 3` unfixed variables has `2 * k + 3` nodes, independently of the
number already fixed to zero. -/
theorem subtree_size (m k : ℕ) :
    (subtree m (k + 3)).size = 2 * k + 3 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
      change (subtree (m + 1) (k + 3)).size + 1 + 1 = 2 * (k + 1) + 3
      rw [ih (m + 1)]
      omega

/-- The complete enumeration is rooted at the left-spine node with no variables fixed. -/
theorem tree_rootLabel (n : ℕ) :
    (tree n).rootLabel = .spine 0 := by
  simpa [tree] using subtree_rootLabel 0 n

/-- In dimensions `n ≥ 3`, the complete enumeration has `2 * n - 3` nodes. -/
theorem tree_size (n : ℕ) (hn : 3 ≤ n) :
    (tree n).size = 2 * n - 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [tree, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_add] using
    subtree_size 0 k

end ReasLib.Optimization.IntegerProgramming.BinaryTripleConstraints
