/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Fubini.DiagramOfCones.Totalization

/-!
# Cone Fubini equivalence

When every row cone is limiting, cone totalization and the row-point
construction form an equivalence of cone categories.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Functor

variable {I : Type u₁} [Category.{v₁} I]
variable {J : Type u₂} [Category.{v₂} J]
variable {C : Type u₃} [Category.{v₃} C]

namespace DiagramOfCones

variable {F : I ⥤ J ⥤ C} (D : DiagramOfCones F)

section

namespace Implementation

/- Proof strategy: use `IsLimit.hom_ext (hD i)` and reduce both sides after
postcomposition with every row projection. -/

/- Proof strategy: apply cone-morphism extensionality; all component isomorphisms have identity
vertex maps. -/

/- Proof strategy: unfold the totalized projection and use the defining factorization through the
limiting row cone. -/

/- Proof strategy: apply cone-morphism extensionality; all component isomorphisms have identity
vertex maps. -/

/- Proof strategy: apply cone-morphism extensionality; every vertex map reduces to an identity. -/

end Implementation

/- Proof strategy: unfold `coneEquivalence`; its forward-functor field is definitionally
`D.totalConeFunctor`. -/

/- Proof strategy: unfold `coneEquivalence`; its inverse field is definitionally
`D.conePointsFunctor hD`. -/

end

end DiagramOfCones

end CategoryTheory.Limits
