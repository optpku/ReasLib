/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compact objects from compact generators

This file gives the bounded-complex presentation of compact objects in the derived category of a
Grothendieck abelian category. The generating family is represented by an object property, its
finite direct sums by `ObjectProperty.additiveClosure`, and direct summands by `Retract`.
-/

@[expose] public section

open CategoryTheory.ObjectProperty

noncomputable section

universe g w v u

namespace CategoryTheory.IsCompactObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{w} A]
variable [IsGrothendieckAbelian.{g} A]

end CategoryTheory.IsCompactObject
