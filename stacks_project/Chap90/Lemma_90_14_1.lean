/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SubringOver.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open Functor
open Functor.SubringOver

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

/- Lemma 90.14.1. Pushforward preserves minimal objects and, over a surjective
base map, reaches every minimal object up to isomorphism. -/

