/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Construction
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Computations.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Computations.Left
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Computations.Right
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Computations.WeakInverse

/-!
# Weak inverses of pseudofunctors

This aggregate exports the basic weak-inverse owner together with the chosen
weak inverse and computation API available for every biequivalence. Import
`WeakInverse.Basic` when only an explicitly supplied weak inverse is needed.
-/
