/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Cofibered.ULiftHom
public import ReasLib.CategoryTheory.Cofibered.Grothendieck
public import ReasLib.CategoryTheory.Groupoid.KernelPair
public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal

/-!
# Associated morphisms of formal objects

Restricted-Yoneda evaluation associates a morphism to each formal object.
Its kernel pair gives a groupoid in functors with the restricted coyoneda as
its object functor.
-/

@[expose] public section

open CategoryTheory CompleteLocalAlgCat
open CofiberedCategoryOver.Groupoids
open scoped BasedFunctor

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.CofiberedCategoryOver.Groupoids

end CategoryTheory.CofiberedCategoryOver.Groupoids

namespace FormalObject

end FormalObject

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors

end
