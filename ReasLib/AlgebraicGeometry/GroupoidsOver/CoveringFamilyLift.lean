/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Covering lifts of a family of 1-morphisms of groupoid fibrations

A family of 1-morphisms `f j : Xj j ⟶ X` of categories fibred in groupoids over
`(Sch/S)_fppf` admits a `τ`-covering family lift of an object `x` of `X` when
some `τ`-covering of the scheme over which `x` lives has an assignment into the
family index together with objects of the selected source stacks whose images
are `2`-isomorphic to the restrictions of `x`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u v

namespace AlgebraicGeometry.Groupoids.Hom

namespace existsCoveringFamilyLift

end existsCoveringFamilyLift

end AlgebraicGeometry.Groupoids.Hom
