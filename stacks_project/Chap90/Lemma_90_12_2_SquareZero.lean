/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor

/-!
# Square-zero extensions as a functor of finite `k`-modules

The assignment `V ↦ k[V]` sends a finite-dimensional vector space to its trivial
square-zero extension, and linear maps induce algebra morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

end ArtinianLocalAlgCat
