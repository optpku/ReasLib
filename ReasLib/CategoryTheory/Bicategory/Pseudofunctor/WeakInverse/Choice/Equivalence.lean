/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Comparison.Left
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Comparison.Right

/-!
# Weak-inverse data for a chosen pseudoinverse

This file packages the source- and target-side comparison equivalences as a
weak inverse and records that the chosen pseudoinverse is a biequivalence.
-/

@[expose] public section

universe wB vB uB wC vC uC

namespace CategoryTheory.Pseudofunctor

open scoped Bicategory

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

end CategoryTheory.Pseudofunctor
