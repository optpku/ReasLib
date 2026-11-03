/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Square
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange.Composition
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of principal-open gluing over a commutative square

The two iterated base changes attached to a commutative square of ring maps
are compared through the composition isomorphism for gluing base change.

@stack 05EQ
-/

@[expose] public section

open CategoryTheory

universe u w

noncomputable section

namespace LocalizedModule.Away.Gluing

variable {R S Rp Sp : Type u}
variable [CommRing R] [CommRing S] [CommRing Rp] [CommRing Sp]
variable {ι : Type w} {f : ι → R}

end LocalizedModule.Away.Gluing
