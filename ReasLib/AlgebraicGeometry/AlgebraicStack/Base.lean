/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base

/-!
# Base fibrations for algebraic stacks

This module re-exports the basic framework for algebraic stacks over a scheme
and the base object for categories fibred in groupoids. The base object is
given by the universe-resized identity fibration, equipped with a canonical
section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
