/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZero

/-!
# Square-zero fibre products in `ArtinianLocalAlgCat`

The fibre product `A ×_k k[I]` is the algebra pullback of `toResidue A` and
`squareZeroToResidue Λ k I`, bundled as an object of `C_Λ`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable (A : ArtinianLocalAlgCat Λ k)
variable (I : Type u) [AddCommGroup I] [Module k I] [Module.Finite k I]

end ArtinianLocalAlgCat
