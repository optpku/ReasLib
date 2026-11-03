/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryHomology.AdjointFactorization
public import ReasLib.CategoryTheory.Fibered.CategoryHomology.Bar.Complex
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Coeffaceable
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.ExactComplex
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Universal
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison-index homology as a homological delta functor

The comparison-index construction for a morphism of fibered categories is packaged here as a
resolution-independent homological delta functor.  The projective left-derived comparison remains
a separate computational companion in `AdjointFactorization`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.FiberedCategoryOver.AdjointFactorization

noncomputable section

universe u v w z

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.AdjointFactorization

variable {B : Type u} [Category.{v} B]
variable {X Y : FiberedCategoryOver.{u, v, w, w} B}

variable (J : GrothendieckTopology Y.total)
variable (K : GrothendieckTopology X.total)
variable [HasSheafify J AddCommGrpCat.{max w z}]
variable [HasSheafify K AddCommGrpCat.{max w z}]

end CategoryTheory.FiberedCategoryOver.FiberHomology.AdjointFactorization
