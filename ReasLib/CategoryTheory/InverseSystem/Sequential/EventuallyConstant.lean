/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Eventually constant sequential inverse systems

This leaf packages eventual constancy together with its eventual value and relates Mathlib's
cofiltered predicate to the transition maps of a sequential inverse system.
-/

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [Category.{v} A]

/-- A sequential inverse system is eventually constant with value `X` when some stage is
isomorphic to `X` and all maps into that stage are eventually invertible. -/
@[stacks 0D6T "eventual value of a sequential inverse system"]
def IsEventuallyConstantWithValue (F : SequentialInverseSystem A) (X : A) : Prop :=
  ∃ n : ℕ, F.IsEventuallyConstantTo (op n) ∧ IsIsomorphic (F.obj (op n)) X

end CategoryTheory.SequentialInverseSystem

end
