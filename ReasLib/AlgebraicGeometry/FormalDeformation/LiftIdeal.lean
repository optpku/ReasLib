/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.Order.Bounds.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Quotient
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger

/-!
# Ideals admitting lifts of objects over Artinian local algebras

The infimum of the ideals admitting a lift is the least such ideal under
Schlessinger's condition (S1) for a surjection with maximally annihilated kernel.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat IsLocalRing

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
