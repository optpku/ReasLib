/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stable power intersections

The intersection of all positive `p`-power images is the residue-field object used by the Epp and
complete-DVR weak-solution statements.  It is defined independently of a chosen residue-field
presentation so that the same object can be transported across local maps and field extensions.

@stack 09F8
@stack 09F5
@stack 09F9
-/

universe u v

namespace PerfectClosure

/-- The stable `p`-power intersection of a monoid. -/
@[stacks 09F5 "stable positive-power intersection",
  stacks 09F8 "stable positive-power intersection",
  stacks 09F9 "stable positive-power intersection"]
def powerIntersection (R : Type u) [Monoid R] (p : ℕ) : Set R :=
  ⋂ n : ℕ+, Set.range (fun y : R ↦ y ^ (p ^ (n : ℕ)))

end PerfectClosure
