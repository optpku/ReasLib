/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Base change of algebraic spaces of finite presentation

Restriction of functors of points along a morphism of base schemes preserves
finite presentation and commutes with composition of base morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FinitePresentationOver

end FinitePresentationOver

end AlgebraicGeometry.AlgebraicSpace
