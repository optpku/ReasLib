/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension

/-!
# Small extensions in the base category

A morphism in `ArtinianLocalAlgCat Λ k` is a small extension when it is
surjective and its kernel is a nonzero principal ideal annihilated by the
source maximal ideal.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

#check (ArtinianLocalAlgCat.maximalIdeal :
  ∀ B : ArtinianLocalAlgCat Λ k, Ideal B.carrier)

namespace IsSmallExtension

variable {B A : ArtinianLocalAlgCat Λ k}

end IsSmallExtension

end ArtinianLocalAlgCat
