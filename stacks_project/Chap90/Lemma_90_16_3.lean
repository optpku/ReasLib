/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.SmallExtension
import StacksCheckRecall

/-!
# Rim-Schlessinger along small extensions

A category cofibered in groupoids over `ArtinianLocalAlgCat Λ k` satisfies (RS)
as soon as the fibre-product condition of Definition 90.16.1 holds along small
extensions.
-/

@[expose] public section

open CategoryTheory


universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

/- Lemma 90.16.3: if `p : F ⥤ ArtinianLocalAlgCat Λ k` is cofibered in groupoids,
then `p` satisfies (RS) as soon as the fibre-product condition of
`HasRimSchlessinger` is assumed only along morphisms `A₂ ⟶ A` that are small
extensions. -/

/- For a functor cofibered in groupoids, the Rim-Schlessinger condition is
equivalent to existence of fibre products lying over ring-level fibre products
along a small extension. -/

/- The Rim-Schlessinger fibre-product condition specializes along small
extensions. -/

end CategoryTheory.Functor
