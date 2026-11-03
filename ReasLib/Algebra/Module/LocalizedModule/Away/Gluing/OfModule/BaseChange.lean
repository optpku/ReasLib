/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base Change of the Gluing Attached to a Global Module

This leaf compares the two canonical ways to obtain target-side
principal-open gluing from a source module: extend the module first, or form
its source gluing first and then base-change that gluing.

@stack 05EL
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

noncomputable section

namespace LocalizedModule.Away.Gluing

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w}

end LocalizedModule.Away.Gluing
