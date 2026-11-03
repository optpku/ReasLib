/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Predeformation categories from residue-fibre slices

The slice over a residue-fibre object of a category cofibered in groupoids is
again a predeformation category under its forgetful projection.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor Opposite
open scoped Bicategory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace CategoryTheory.BasedFunctor

variable {G : Type v} [Category.{w} G]

end CategoryTheory.BasedFunctor
