/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Along

/-!
# Schlessinger's condition (S2) along `squareZero Λ k V`

Condition (S2) is stated for cospans over `A ⟶ k ← dualNumber Λ k`. The same two
clauses, with `dualNumberToResidue Λ k` replaced by `squareZeroToResidue Λ k V`,
are the parameterized property `HasSchlessingerS2Along`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

variable {F : Type v} [Category.{w} F]

end CategoryTheory.Functor
