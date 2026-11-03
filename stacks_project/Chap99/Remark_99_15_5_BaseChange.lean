/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Category
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize
public import stacks_project.Chap77.«77_7_1_1_IsomorphismFunctor»
public import stacks_project.Chap99.«99_15_1_1_Curves»

/-!
# Base-change pair category of families of curves

For an algebraic space `B` over a scheme `S`, the pair category `B-Curves` is the
costructured-arrow category of `Curves.p S ⋙ ofOverFunctor S` into `B`. It is the
apex of a 2-fibre product square over `Curves → Sch` along `(Sch/B) → Sch`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces

namespace CurvesGroupoidsOver

end CurvesGroupoidsOver

end AlgebraicGeometry.AlgebraicSpace.Spaces
