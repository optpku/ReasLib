/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryHomology.Bar.Complex
public import ReasLib.CategoryTheory.Fibered.CategoryHomology
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Projection
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Coeffaceable
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.ExactComplex
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Universal
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber bar homology as a delta functor

The chain-level fiber Bar construction is sheafified degreewise on the base site.  Its homology
therefore carries a canonical homological delta-functor structure, independent of projective
resolutions or a chosen derived-category model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v wX vX w

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.Bar

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable [UnivLE.{max wX vX, w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasSheafify (X.p.inheritedTopology J) AddCommGrpCat.{w}]

end CategoryTheory.FiberedCategoryOver.FiberHomology.Bar
