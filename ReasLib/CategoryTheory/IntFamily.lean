/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Integer-Indexed Views of Finite Families

This leaf extends a finite family of objects by the zero object to an
integer-indexed family, using the reverse of the standard `Fin (n + 1)`
ordering. It is independent of arrows, complexes, and triangulated structure.
-/

open scoped ZeroObject

universe v u

namespace CategoryTheory

namespace IntFamily

section

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D]
variable {n : ℕ}

/-- Stacks 0DW1: extend a finite family of objects by zero to an integer-indexed family, with the
finite ordering reversed. -/
@[stacks 0DW1]
noncomputable def reverseOfFin (X : Fin (n + 1) → D) : ℤ → D := fun k ↦
  if 0 ≤ k ∧ k ≤ n then
    X (Fin.rev (Fin.ofNat (n + 1) k.toNat))
  else
    0

end

end IntFamily

end CategoryTheory
