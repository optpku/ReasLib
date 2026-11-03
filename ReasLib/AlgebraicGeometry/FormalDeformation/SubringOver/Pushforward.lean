/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Coimage
public import ReasLib.AlgebraicGeometry.FormalDeformation.SubringOver
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger
public import ReasLib.CategoryTheory.Cofibered.Pushforward

/-! # Pushforward of subring-over objects and minimality -/

@[expose] public section

open CategoryTheory IsLocalRing
open Functor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

namespace SubringOver

end SubringOver

end CategoryTheory.Functor
