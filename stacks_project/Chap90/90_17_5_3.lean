/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts.SquareZero

/-!
# Comparison of lifts along a square-zero fibre product
-/

@[expose] public section

open CategoryTheory IsLocalRing
open CategoryTheory.Functor CategoryTheory.Functor.Fiber ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {A' A : ArtinianLocalAlgCat Λ k}

/- 90.17.5.3: a chosen residue pushforward induces the comparison
from lifts of `x` to `A' ×_k k[I]` to pairs of lifts of `x` to `A'` and of `x0` to `k[I]`,
where `I` is the kernel annihilated by the maximal ideal. -/

