/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Pair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input

/-!
# Morphisms into the finite-part functor

A morphism of algebraic spaces `f : X ⟶ Y` over a scheme `S` determines the
structure map `(X/Y)_fin ⟶ Y` and a canonical identification of morphisms
`T ⟶ (X/Y)_fin` with descended finite-open pairs `(a, Z)` over an algebraic space `T`,
recorded by the morphism `a` and the open of `|T ×_Y X|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FinitePart

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace Descended

end Descended

end FinitePart

end AlgebraicGeometry.AlgebraicSpace
