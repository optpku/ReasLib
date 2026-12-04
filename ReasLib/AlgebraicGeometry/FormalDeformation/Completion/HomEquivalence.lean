/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion.Unit

/-!
# Formal deformation completion

This module re-exports the API for completion over complete local algebras and
restriction to Artinian local algebras. The exports include formal objects and
pushforward for cofibered categories in groupoids.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat
open scoped BasedFunctor

noncomputable section

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.CofiberedCategoryOver.Groupoids

open BasedCategory

set_option backward.privateInPublic true

end CategoryTheory.CofiberedCategoryOver.Groupoids
end
