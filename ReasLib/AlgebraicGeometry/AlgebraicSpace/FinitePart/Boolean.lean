/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.SymmDiff
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Opens

/-!
# Boolean operations on finite-part sections

For a separated morphism `f : X ⟶ Y` of algebraic spaces, compatible finite-part
pairs `(a, Z)` over a scheme `T` are closed in `|T ×_Y X|`. Union, intersection,
and set-difference therefore remain finite-part opens, and define fibrewise Boolean operations on `FinitePart.Point`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace Point

variable {f : X ⟶ Y} {T : Over S}

end Point

end AlgebraicGeometry.AlgebraicSpace.FinitePart
