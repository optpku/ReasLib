/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Logic.Equiv.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.CategoryTheory.Fibered.Lifts
public import ReasLib.CategoryTheory.Fibered.Lifts.Pushforward
public import ReasLib.CategoryTheory.Fibered.StronglyCocartesian.Chosen

/-!
# Lift classes along fibre squares

Under the Rim-Schlessinger condition, a fibre square in `ArtinianLocalAlgCat`
with a surjective leg induces bijections on isomorphism classes of lifts.
-/

@[expose] public section

open CategoryTheory
open Functor Fiber

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
