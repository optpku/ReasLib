/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Automorphisms

/-!
# Automorphism pushforward along `k[ε] ⟶ k`

Given a morphism of a category cofibered in groupoids over `ArtinianLocalAlgCat Λ k`
lying over `k[ε] ⟶ k`, cartesian fill-in of `φ.op` induces a pushforward map on fibre
automorphisms.
-/

@[expose] public section

open CategoryTheory IsHomLift ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
