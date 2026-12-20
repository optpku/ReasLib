/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Action.NatInt

/-!
# Extending a Natural Grading to the Integers

An `ℕ`-indexed direct sum has a canonical `ℤ`-grading obtained by putting the
negative components equal to zero.  This file packages that construction,
its component equivalences, and its direct-sum decomposition.

The degree action is imported from `AddAction.natInt`; this leaf owns only the
direct-sum transport.  Keeping those owners separate lets graded-module and direct-sum users
share one action instance without importing the other construction.
-/

@[expose] public section

noncomputable section

universe u v w

namespace DirectSum

variable {R : Type u} [Semiring R]
variable (A : ℕ → Type v) [∀ n, AddCommMonoid (A n)] [∀ n, Module R (A n)]

/-- The integer grading obtained from an `ℕ`-indexed direct sum by extending
the grading by zero in negative degrees. -/
@[stacks 00K8 "nonnegative grading extended to the integers"]
def natToIntGrading (d : ℤ) : Submodule R (DirectSum ℕ A) :=
  if 0 ≤ d then LinearMap.range (DirectSum.lof R ℕ A d.toNat) else ⊥

end DirectSum
