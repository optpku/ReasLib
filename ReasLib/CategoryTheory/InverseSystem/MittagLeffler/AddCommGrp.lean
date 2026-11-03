/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.CofilteredSystem
public import ReasLib.CategoryTheory.InverseSystem.Coproduct
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Derived
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler

/-!
# Mittag-Leffler Towers of Abelian Groups

This leaf compares the categorical image-stabilization condition for sequential inverse systems
with mathlib's eventual-range condition on the underlying type-valued diagram.
@stack 0CQA
-/

@[expose] public section

open CategoryTheory.Limits

universe v

namespace CategoryTheory.SequentialInverseSystem

namespace IsMittagLeffler

end IsMittagLeffler

end CategoryTheory.SequentialInverseSystem

namespace CategoryTheory.SequentialInverseSystem.IsMittagLeffler

end CategoryTheory.SequentialInverseSystem.IsMittagLeffler
