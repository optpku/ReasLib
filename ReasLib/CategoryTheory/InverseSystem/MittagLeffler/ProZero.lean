/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.AddCommGrp
public import ReasLib.CategoryTheory.Pro.Sequential.Zero
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero sequential pro-objects of abelian groups

This leaf is the bridge between the presentation-independent `Pro.HasValue` interface and the
inverse-limit/derived-limit criteria used for sequential systems of abelian groups.
@stack 091C
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

universe v

namespace CategoryTheory.Pro.HasValue

end CategoryTheory.Pro.HasValue
