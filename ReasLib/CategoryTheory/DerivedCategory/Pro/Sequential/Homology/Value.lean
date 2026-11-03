/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Diagram
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Value
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Values of bounded sequential derived pro-objects

Uniform cohomological bounds reduce essential constancy of a sequential derived tower to
essential constancy of its finitely many relevant homology towers.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ZeroObject

universe w u v

namespace CategoryTheory.DerivedCategory.Pro.Sequential.Homology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.DerivedCategory.Pro.Sequential.Homology
