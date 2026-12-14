/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.CategoryTheory.Functor.MappingPath
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Factorization
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Groupoid
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.RightFactor
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.Pasting
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Postcompose

/-!
# Dotted arrows

Aggregate entry point for dotted-arrow objects, their solution category, factorization API,
locally groupoidal specialization, and postcomposition. Focused consumers may import the
corresponding leaf directly.
-/
