/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import ReasLib.CategoryTheory.Monoidal.Cartesian.PseudoTorsor
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Isom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Isom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Group and action structures on Isom algebraic spaces

The diagonal Isom space `Isom_X(y, y)` is a group algebraic space over `T` via
identity, composition, and inversion of fibre isomorphisms. Off the diagonal,
`Isom_X(x, y)` carries the postcomposition action of `Isom_X(y, y)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Functor Limits
open FiberedCategoryOver.Groupoids
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Isom

end AlgebraicGeometry.AlgebraicStack.Isom
