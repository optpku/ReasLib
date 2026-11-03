/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Prorepresentable

/-!
# Induced maps of restricted coyoneda functors

A morphism `f : R ⟶ S` in `CompleteLocalAlgCat Λ k` induces a natural transformation
`restrictedCoyoneda S ⟶ restrictedCoyoneda R` by precomposition, restricted along
the inclusion of `ArtinianLocalAlgCat`.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat
