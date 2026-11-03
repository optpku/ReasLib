/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Residue
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open scoped DualNumber

universe u

namespace DualNumber

variable (k : Type u) [Field k]

end DualNumber
