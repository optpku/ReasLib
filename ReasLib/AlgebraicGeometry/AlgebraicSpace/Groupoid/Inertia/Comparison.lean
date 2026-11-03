/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Composition
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.Objects
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Atlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Inertia.Presentation

/-!
# Comparison of inertia of a quotient stack with the inertia presentation

A pair `(x, g)` in the inertia of `[U/_p R]` over `T` is a `T`-point of the stabilizer,
and an intertwiner is a `T`-point of `R'`. This yields a cartesian functor
`I_{[U/_p R]} ⟶ [G/_p R']`. After stackification, there exists a cartesian
equivalence `I_{[U/R]} ⟶ [G/R']`.
-/

@[expose] public section

-- Local declaration justification (module visibility): exposed pullback and over-category
-- constructions reference private compatibility proof arguments. Their computational maps
-- remain explicit; this option only permits those private proof dependencies.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace CategoryTheory.Limits
open Functor.IsFibered.InGroupoids.Stackification
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
