/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.CategoryTheory.Abelian.SubobjectCardinal
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded Objects in Grothendieck Abelian Categories

The canonical separator of a Grothendieck abelian category specializes the general bounded
subobject-cardinality API to a reusable essential-smallness instance and a set of isomorphism
class representatives.
-/

open CategoryTheory

universe w v u

namespace CategoryTheory.ObjectProperty.SubobjectCardinal

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

end CategoryTheory.ObjectProperty.SubobjectCardinal
