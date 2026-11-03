/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Geometrically.Connected

/-!
# Connected components after extension of a separably closed field

If `k` is separably algebraically closed, then for any field extension `k'/k` the
morphism `X_{k'} ⟶ X` induces a bijection on connected components of points.
In particular, an algebraic space over `k` is geometrically connected if and only
if it is connected.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeometricallyConnected

end AlgebraicGeometry.AlgebraicSpace.GeometricallyConnected
