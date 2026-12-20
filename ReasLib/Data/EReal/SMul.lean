/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic

/-!
# Real scalar multiplication on extended reals

The `SMul ℝ EReal` instance defines scalar multiplication by coercing
the real scalar into `EReal` and multiplying there. The evaluation
lemma exposes this formula, allowing positive homogeneity to be stated
with ordinary scalar notation.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 1, for the
  positive homogeneity application.
-/

public section

namespace EReal

/-- The canonical real scalar action on `EReal` multiplies by the coerced real. -/
noncomputable instance instSMulReal : SMul ℝ EReal where
  smul a x := (a : EReal) * x

/-- Scalar multiplication of an extended real by a real is multiplication by its coercion. -/
@[simp] theorem real_smul_def (a : ℝ) (x : EReal) : a • x = (a : EReal) * x :=
  rfl

end EReal
