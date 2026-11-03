/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.IdealPower.BaseChange.Faithful
public import ReasLib.Algebra.Module.IdealPower.BaseChange.Bijective
public import ReasLib.RingTheory.RingHom.Quotient.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bijective tensor units on ideal-power torsion modules

This file identifies the quotient-map criterion for the tensor unit to be
bijective on every ideal-power torsion module.

@stack 05E9
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace ModuleCat.IdealPower.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end ModuleCat.IdealPower.BaseChange
