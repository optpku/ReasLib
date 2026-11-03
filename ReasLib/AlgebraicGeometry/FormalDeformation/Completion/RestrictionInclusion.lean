/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.Prorepresentable
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Restriction of a based category over `Ĉ_Λ` along `C_Λ ↪ Ĉ_Λ`

Objects of `BasedCategory.RestrictInclusion X` are objects of a based category `X` over
`CompleteLocalAlgCat Λ k` whose base is the image of an Artinian algebra. This is the
strict pullback of `X.p` along `ArtinianLocalAlgCat.inclusion`.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory ArtinianLocalAlgCat
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedCategory

namespace RestrictInclusion

end RestrictInclusion

end CategoryTheory.BasedCategory

namespace CategoryTheory.CofiberedCategoryOver.Groupoids

end CategoryTheory.CofiberedCategoryOver.Groupoids
