/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import ReasLib.RingTheory.Polynomial.Numerical
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integer-valued rational polynomials

A polynomial over `ℚ` is integer-valued when it sends every integer to an integer.
-/

@[expose] public section

namespace Polynomial

/-- A rational polynomial is integer-valued if its evaluation at every integer lies in
the image of `algebraMap ℤ ℚ`. -/
@[stacks 027X]
def IsIntegerValued (f : Polynomial ℚ) : Prop :=
  ∀ n : ℤ, f.eval (algebraMap ℤ ℚ n) ∈ Set.range (algebraMap ℤ ℚ)

namespace IsIntegerValued

/-- Integer evaluation of an integer-valued rational polynomial is the numerator of
its rational evaluation. -/
def evalInt {p : Polynomial ℚ} (hp : p.IsIntegerValued) (n : ℤ) : ℤ :=
  (p.eval (algebraMap ℤ ℚ n)).num

end IsIntegerValued

end Polynomial
