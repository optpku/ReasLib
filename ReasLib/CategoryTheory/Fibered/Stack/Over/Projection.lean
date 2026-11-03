/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over.Basic
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Strict
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection constructors for bundled stacks

This file owns the forgetful strict pseudofunctor and the constructors that bundle a projection
functor carrying a stack condition.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

end CategoryTheory
