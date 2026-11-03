/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.Algebra.Category.ModuleCat.IdealPower.BaseChange
public import ReasLib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithful base change on ideal-power torsion modules

The four equivalent flatness and faithfulness conditions are stated using the
canonical quotient map and the restricted extension-of-scalars functor.

@stack 05E7
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleCat.IdealPower.BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end ModuleCat.IdealPower.BaseChange
