/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Localization.FiniteShapes
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Preadditive

/-!
# Abelian Localizations

Let `W` be a morphism property on an abelian category.  A left calculus of fractions gives
cokernels in `W.Localization`, a right calculus gives kernels, and the two structures together
make the localization abelian.  The preservation half is inherited from the finite-shape
localization API.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory

open MorphismProperty

namespace MorphismProperty.Localization

variable {C : Type u} [Category.{v} C] [Abelian C]

end MorphismProperty.Localization

end CategoryTheory
