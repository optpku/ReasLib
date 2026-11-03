/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SelfPullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Kernel
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroPullback

/-!
# Comparison isomorphism `A' ×_A A' ≅ A' ×_k k[I]`

For a surjection `f : A' ⟶ A` whose kernel `I` is annihilated by `m_{A'}`, the map
`g(a1, a2) = residue(a1) ⊕ (a2 - a1)` induces an isomorphism of objects of `C_Λ`
sending `(a1, a2)` to `(a1, g(a1, a2))` and commuting with first projections to `A'`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {A A' : ArtinianLocalAlgCat Λ k}

end ArtinianLocalAlgCat
