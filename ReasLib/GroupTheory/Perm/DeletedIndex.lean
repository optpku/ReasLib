/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.CrossRefAttribute

/-! @stack 01FH -/

@[expose] public section

namespace Equiv.Perm

/-- Delete the source index `j` from a permutation of `Fin (n + 1)`.

The result acts on the complementary `Fin n` after the deleted source and target positions have
both been moved to the distinguished zero position. This auxiliary permutation is used for
compatibility of the alternating Čech differential in Stacks 01FH. -/
@[stacks 01FH "permutation after deleting one index"]
abbrev deleteAt {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  (Equiv.Perm.decomposeFin ((τ j).cycleRange * τ * j.cycleRange.symm)).2

end Equiv.Perm

end
