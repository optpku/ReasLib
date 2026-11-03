/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.ModuleCriterion.Consequences
public import ReasLib.RingTheory.Ideal.Principal

import Mathlib.Tactic.CrossRefAttribute

/-!
# Quotient-module obstructions to Beauville-Laszlo glueability

An explicit nonzero quotient class which is killed by a power of `f` and vanishes after tensoring
with the principal-adic completion obstructs module glueability.  This is the algebraic core of the
smooth-germ counterexample in Example 15.91.12.

@stack 0BNY
-/

@[expose] public section

noncomputable section

universe u

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R : Type u} [CommRing R]
variable {f φ : R}

end LocalizedModule.Away.BeauvilleLaszlo
