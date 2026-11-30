module

public import Mathlib.Basic.Real.Basic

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
