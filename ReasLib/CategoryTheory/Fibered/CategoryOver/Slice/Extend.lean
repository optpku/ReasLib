/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictSlice
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Strict
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Composition
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extension along a fibration in groupoids

Postcomposition with a fibration in groupoids `G : B ⥤ C` sends a fibred
category over `B` to a fibred category over `C`, equipped with its canonical
morphism to `FiberedCategoryOver.ofFunctor G`.  This construction is
independent of any topology or stack condition. A faithful such `G` also gives
the functorial action in `Slice.Extend.Functor`; taking `G = Over.forget U`
recovers extension from the slice base `C/U`.
-/

@[expose] public section

universe uB vB uC vC

namespace CategoryTheory.FiberedCategoryOver.Slice.Extend

open Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type uB} {C : Type uC}
variable [Category.{vB} B] [Category.{vC} C]

namespace basedHom

end basedHom

namespace basedHom

end basedHom

namespace hom

end hom

end CategoryTheory.FiberedCategoryOver.Slice.Extend
