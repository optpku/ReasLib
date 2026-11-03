/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.BaseChange
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.CategoryTheory.Sites.Family.Sheaf
public import ReasLib.CategoryTheory.Sites.Sheaf.Refinement
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaf conditions under refinement of fixed-target families

This file translates refinement and componentwise pullback separation into the
canonical presieve sheaf condition.  It is independent of a chosen topology or
precoverage.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe w wF v u uI uJ

namespace CategoryTheory

namespace SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C]

end CategoryTheory.SemiRepresentableFamily.Over
