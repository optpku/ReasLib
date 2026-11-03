/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Pullback

/-!
# Fibre squares under (RS)

Under the Rim-Schlessinger condition, a commutative square in the total category
that lies over a ring-level fibre product along a surjection is itself a fibre square.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

/- Lemma 90.16.2: If `p : F ⥤ ArtinianLocalAlgCat Λ k` is cofibered in groupoids and
satisfies (RS), then any commutative square in `F` lying over a fibre-product square
`A₁ ×_A A₂` in `ArtinianLocalAlgCat Λ k` with `A₂ ⟶ A` surjective is itself a fibre
square in `F`. -/

