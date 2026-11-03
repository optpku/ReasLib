/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Fubini.DiagramOfCocones.Totalization

/-!
# Cocone Fubini equivalence

When every row cocone is colimiting, cocone totalization and the row-point
construction form an equivalence of cocone categories.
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

namespace DiagramOfCocones

variable {F : I ⥤ J ⥤ C} (D : DiagramOfCocones F)

section

namespace Implementation

/- Proof strategy: use `IsColimit.hom_ext (hD i)`; after precomposition with every row leg the
claim is `α.w`. -/

/- Proof strategy: apply cocone-morphism extensionality; all component isomorphisms have identity
vertex maps. -/

/- Proof strategy: unfold the totalized leg and use the defining factorization through the
colimiting row cocone. -/

/- Proof strategy: apply cocone-morphism extensionality; all component isomorphisms have identity
vertex maps. -/

/- Proof strategy: apply cocone-morphism extensionality; every vertex map reduces to an identity. -/

end Implementation

/- Proof strategy: unfold `coconeEquivalence`; its forward-functor field is definitionally
`D.totalCoconeFunctor`. -/

/- Proof strategy: unfold `coconeEquivalence`; its inverse field is definitionally
`D.coconePointsFunctor hD`. -/

end

end DiagramOfCocones

end CategoryTheory.Limits
