/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Comparison
import StacksCheckRecall

/-!
# 2-categorical form of the Rim-Schlessinger condition

A category cofibered in groupoids over `ArtinianLocalAlgCat Λ k` satisfies (RS) if and
only if the fibre-category comparison of (90.10.1.1) is an equivalence along fibre
products whose second leg is surjective, and equivalently along small extensions.
-/

@[expose] public section

open CategoryTheory Functor Limits

open scoped CategoricalPullback

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

/- Lemma 90.16.4: if `p : F ⥤ ArtinianLocalAlgCat Λ k` is cofibered in groupoids,
then the following are equivalent: `p` satisfies (RS); the comparison functor
`fiberComparison p χ h.w` of (90.10.1.1) is an equivalence of categories whenever
`A₂ ⟶ A` is surjective; and the same comparison is an equivalence whenever
`A₂ ⟶ A` is a small extension. -/

/- The Rim-Schlessinger condition is equivalent to the fibre-category comparison of
(90.10.1.1) being an equivalence along every fibre-product square with a surjective
second leg. -/

/- The Rim-Schlessinger condition is equivalent to the fibre-category comparison of
(90.10.1.1) being an equivalence along every fibre-product square whose second leg
is a small extension. -/

/- Under (RS), the fibre-category comparison of (90.10.1.1) is an equivalence along
every fibre-product square with a surjective second leg. -/

