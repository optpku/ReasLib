/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfSite
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.CategoryTheory.EssentialImage

/-!
# Fully faithful enlargement of the site of algebraic spaces

The inverse-image functor for a scheme-compatible inclusion of chosen big fppf
sites restricts to algebraic spaces. Its essential image is described by two
locally surjective maps from objects of the smaller site.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

end AlgebraicGeometry.ChosenBigFppfSite
