/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Coimage
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.CospanPullback
public import ReasLib.CategoryTheory.Fibered.Lifts.Pushforward

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal

/-!
# Self fibre products in `ArtinianLocalAlgCat`

The fibre product `A' ×_A A'` of a morphism `f : A' ⟶ A` with itself is the algebra
pullback of `f.hom` along itself, bundled as an object of `C_Λ`.
It specializes the cospan pullback using the identity of `A'`: the diagonal splits
the first projection, so no surjectivity assumption on `f` is needed.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {A A' : ArtinianLocalAlgCat Λ k}

end ArtinianLocalAlgCat
open CategoryTheory
open Functor Fiber ArtinianLocalAlgCat

universe v w

variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

variable {A A' : ArtinianLocalAlgCat Λ k}

end CategoryTheory.Functor
