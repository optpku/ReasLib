/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.CategoryTheory.Fibered.Stack.Prestack
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Prestack prerequisites for algebraic spaces

This module re-exports the functor associating an algebraic space over `S` to a scheme
over `S`, along with the framework for descent of morphisms in fibered categories.
It also exposes over categories and the Grothendieck topologies induced on them.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

end AlgebraicGeometry.AlgebraicSpace.Spaces
