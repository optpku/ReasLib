/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Tower
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Pro.Sequential.Shift

@[expose] public section

/-!
# Pro-Isomorphisms of Derived Sequential Inverse Systems

@stack 091B

This module defines the pro-object realization of the stagewise tower and its
induced morphism property. It does not depend on a model for derived inverse
limit.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

namespace Pro

end Pro

end CategoryTheory.DerivedLimit
