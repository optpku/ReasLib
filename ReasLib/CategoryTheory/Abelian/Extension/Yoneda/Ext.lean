/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Ext
public import ReasLib.CategoryTheory.Abelian.Extension.Yoneda.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Yoneda Extensions and Higher Ext

This file compares positive-degree Yoneda extensions with the canonical derived-category groups
`Ext B A n`.  The comparison is recursive: degree one uses fixed-endpoint extension classes, and
each successor step composes with the short exact sequence removed by `Quotient.obj`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian

noncomputable section

universe w v u

namespace CategoryTheory.YonedaExtension

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A B : C}

namespace Degree

end Degree

end CategoryTheory.YonedaExtension
