/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation

/-!
# Locally of finite presentation morphisms of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` that is
representable by algebraic spaces is locally of finite presentation when every
representing morphism of algebraic spaces `Fy ⟶ ofOver U` is locally of finite
presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- A 1-morphism of categories fibred in groupoids over `Over S` is locally of
finite presentation when it is representable by algebraic spaces and every
representing morphism `fy : Fy ⟶ ofOver U` is a locally of finite presentation
morphism of algebraic spaces. -/

namespace LocallyOfFinitePresentation

/- The identity 1-morphism of a category fibred in groupoids is locally of
finite presentation. -/

/- A representing morphism of algebraic spaces for a locally of finite
presentation 1-morphism is locally of finite presentation. -/

/- A locally of finite presentation 1-morphism is representable by algebraic
spaces. -/

/- A 1-morphism is locally of finite presentation if and only if it is
representable by algebraic spaces and every representing morphism of algebraic
spaces is locally of finite presentation. -/

end LocallyOfFinitePresentation

end AlgebraicGeometry.Groupoids.Hom
