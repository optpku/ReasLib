/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.Algebra.Category.CommRingCat.IdealPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Limits of Ideal-Power Quotient Rings

Adic completeness identifies a ring with the inverse limit of its positive ideal-power
quotients.  The `LimitCone` below retains the canonical quotient cone itself, so downstream
restriction-of-scalars constructions use the expected quotient maps definitionally.
@stack 09AV
@stack 09AW
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace CategoryTheory.CommRingCat.IdealPower.Positive

variable {A : Type u} [CommRing A]

end CategoryTheory.CommRingCat.IdealPower.Positive
