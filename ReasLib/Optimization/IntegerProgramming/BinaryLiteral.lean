/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Binary literals

A literal names a coordinate or its complement. Its value at a real vector is
`x j` for the positive literal and `1 - x j` for the complemented literal.
The predicate `binaryLiteralIsOne` expresses that a literal is active at a
given point by requiring its value to equal one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 9.
-/

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming

universe u

/-- A binary literal is either a binary variable `x_j` or its complement `1 - x_j`. -/
inductive BinaryLiteral (B : Type u)
  | var : B → BinaryLiteral B
  | neg : B → BinaryLiteral B
deriving DecidableEq

/-- The value of a binary literal at a real vector `x`. Positive literals evaluate to `x_j`,
while complemented literals evaluate to `1 - x_j`. -/
def binaryLiteralValue (x : B → ℝ) : BinaryLiteral B → ℝ
  | .var j => x j
  | .neg j => 1 - x j

/-- Evaluating a variable literal returns the corresponding coordinate of `x`. -/
@[simp] theorem binaryLiteralValue_var (x : B → ℝ) (j : B) :
    binaryLiteralValue x (.var j) = x j :=
  by simp [binaryLiteralValue]

/-- Evaluating a complemented literal returns one minus the corresponding coordinate of `x`. -/
@[simp] theorem binaryLiteralValue_neg (x : B → ℝ) (j : B) :
    binaryLiteralValue x (.neg j) = 1 - x j :=
  by simp [binaryLiteralValue]

/-- A binary literal is active at `x` when its value is `1`. -/
def binaryLiteralIsOne (x : B → ℝ) (l : BinaryLiteral B) : Prop :=
  binaryLiteralValue x l = 1


end ReasLib.Optimization.IntegerProgramming
