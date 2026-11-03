/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Functor
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber

/-!
# Tangent space of a predeformation functor

The tangent space of a predeformation functor is its value at the dual-number
object of `ArtinianLocalAlgCat Λ k`.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor.IsPredeformationFunctor

end CategoryTheory.Functor.IsPredeformationFunctor
