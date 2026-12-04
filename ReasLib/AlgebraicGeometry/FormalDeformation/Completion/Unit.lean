/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion.RestrictionInclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion.Restriction
public import ReasLib.CategoryTheory.Cofibered.Pushforward

/-!
# Imports for the unit of formal completion

This module re-exports the formal completion and restriction constructions used for
categories cofibered in groupoids over Artinian local algebras. Completion sends a
formal object to its complete local base, and restriction uses the inclusion of
Artinian local algebras into complete local algebras. The exports also include
categorical pushforward and universe lifting.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory ArtinianLocalAlgCat CompleteLocalAlgCat Functor IsLocalRing
open scoped BasedFunctor

noncomputable section

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FormalObject

end FormalObject

namespace CategoryTheory.BasedCategory.RestrictInclusion

variable {S : Type v} [Category.{v} S]

end CategoryTheory.BasedCategory.RestrictInclusion

namespace CategoryTheory.CofiberedCategoryOver.Groupoids

open BasedCategory StronglyCocartesianLift

end CategoryTheory.CofiberedCategoryOver.Groupoids
end
