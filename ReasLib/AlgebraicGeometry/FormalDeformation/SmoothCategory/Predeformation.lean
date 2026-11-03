/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothCategory

/-!
# Smooth morphisms of predeformation categories

A smooth morphism between predeformation categories is essentially surjective and identifies
absolute smoothness of its source and target.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F G : Type w} [Category.{v} F] [Category.{v} G]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor

namespace CategoryTheory.Functor

end CategoryTheory.Functor
