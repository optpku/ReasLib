/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.OverPostScheme
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Restriction

/-!
# Pullback of presheaves along objects of groupoid fibrations

Selected cartesian Yoneda evaluation transports presheaves on a groupoid
fibration to the big site of the scheme underlying an object. Further
precomposition with the small étale forgetful functor gives small étale
restriction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u a b

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
