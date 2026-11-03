/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Groupoid.KernelPair.Quotient

/-!
# Canonical morphism from a kernel-pair quotient

A morphism `f : U ⟶ F` of categories cofibered in groupoids induces a based functor
`[f] : [U/R] ⥤ᵇ F` over `C`, sending a Grothendieck object `(T, x)` to the image of `x`
under `f` and a Grothendieck arrow to the composite of the image lift with the inverse of
the corresponding kernel-pair isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]
variable {U : C ⥤ Type (max v w)}
variable {F : CofiberedCategoryOver.Groupoids.{u, v, max u (max v w), v} C}

end CategoryTheory.GroupoidInFunctors
