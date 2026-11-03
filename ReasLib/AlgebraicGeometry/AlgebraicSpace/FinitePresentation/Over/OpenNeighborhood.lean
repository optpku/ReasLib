/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.BaseChange.Identity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.NeighborhoodGluing

/-!
# Neighborhood 2-colimit of algebraic spaces of finite presentation

The 2-colimit of `FP_{U'}` as `U'` runs over open neighborhoods of `s` containing
`U`, modeled by localizing the Grothendieck construction of the base-change
pseudofunctor at fibrewise isomorphisms, and the comparison functor to the
stalk-gluing 2-fibre product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoricalPullback
open scoped CategoricalPullback
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver

namespace OpenNeighborhood

end OpenNeighborhood

end AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver
