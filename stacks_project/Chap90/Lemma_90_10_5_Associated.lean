/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Associated

/-!
# Associated functor of isomorphism classes

The covariant functor sending an object `A` of `ArtinianLocalAlgCat Λ k` to the type of
isomorphism classes in the fibre of a cofibered groupoid `p` over `A`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
