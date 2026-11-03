/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo
public import ReasLib.RingTheory.AdicCompletion.Principal.Regular

import Mathlib.Tactic.CrossRefAttribute

/-!
# Beauville-Laszlo glueing along a regular element

The principal-adic completion of a ring and localization away from a nonzerodivisor form a
Beauville-Laszlo glueing pair.

@stack 0BNS
-/

@[expose] public section

universe u

open scoped nonZeroDivisors

namespace LocalizedModule.Away.BeauvilleLaszlo

variable {R : Type u} [CommRing R]

end LocalizedModule.Away.BeauvilleLaszlo
