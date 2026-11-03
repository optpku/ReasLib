/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Subfield.RationalPoints
import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed intersections of rational points

@stack 07P3

For a finite coordinate type, nonzero rational points of a `K`-submodule descend through a
nonempty downward-directed family of subfields.  The finite index is a genuine hypothesis of the
descent statement; the coordinate construction itself is intentionally available without it.
-/

@[expose] public section

universe u v w

namespace Submodule.RationalPoints

variable {K : Type u} [Field K]
variable {A : Type v} {ι : Type w} [Finite ι]

-- Proof strategy: choose a finite enumeration of `ι`, run the coordinate induction from the
-- source descent argument, and use `Subfield.mem_iInf` to identify the descended coordinates.

-- Proof strategy: rewrite `h_inter` and apply `ne_bot_iff_iInf`; no new finite-coordinate
-- argument is needed in this source-facing bridge.

-- Proof strategy: convert each side with `Submodule.ne_bot_iff`, then use
-- `ne_bot_iff_of_eq_iInf`; the coordinate carrier and its membership API remain unchanged.

end Submodule.RationalPoints
