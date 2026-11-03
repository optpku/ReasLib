/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallAtlas
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Square

/-! # Small, actual étale squares over a morphism of algebraic spaces

Both vertices are indexed by the existing affine atlas sites in universe u.
The edge is a scheme morphism over S, not a selected geometric inverse image.
All morphisms of squares are retained, including those changing atlas lifts.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Squares

variable {S : Scheme.{u}}

variable {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Squares
