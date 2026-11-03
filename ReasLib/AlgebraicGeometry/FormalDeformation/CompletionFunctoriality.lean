/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction

/-!
# Functoriality of completion

Based functors and vertical natural transformations act stagewise on formal objects.
These actions define a strict pseudofunctor on categories cofibered in groupoids.
-/

@[expose] public section

open CategoryTheory CofiberedCategoryOver.Groupoids ObjectProperty
open scoped BasedFunctor Bicategory

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

noncomputable section

namespace FormalObject

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section

end

end FormalObject

namespace CategoryTheory.Functor

end CategoryTheory.Functor

end
