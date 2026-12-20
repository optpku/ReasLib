/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Sigma.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Words in a Graded Set

This leaf contains the concrete word combinatorics used by free graded
algebras.  It is independent of differentials and resolution constructions.
-/

universe v

namespace CochainDGAlgebra.Free

/-- The total degree of a word in a graded set is the sum of the degrees of its letters. -/
@[stacks 0BZ7 "graded word degree"]
def wordDegree (S : ℤ → Type v) : List (Sigma S) → ℤ
  | [] => 0
  | x :: xs => x.1 + wordDegree S xs

/-- The words in a graded set with a specified total degree. -/
@[stacks 0BZ7 "homogeneous words in graded generators"]
def WordsOfDegree (S : ℤ → Type v) (n : ℤ) : Type v :=
  { w : List (Sigma S) // wordDegree S w = n }

end CochainDGAlgebra.Free
