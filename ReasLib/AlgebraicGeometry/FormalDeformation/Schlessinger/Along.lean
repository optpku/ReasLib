/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Types
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZero

/-!
# Schlessinger's condition (S2) along finite square-zero extensions

The square-zero condition is diagram completion and vertical comparison over
`A ⟶ k ← squareZero Λ k V`. Ordinary (S2) implies this condition for every
finite `k`-module `V`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

variable {F : Type v} [Category.{w} F]

end CategoryTheory.Functor
