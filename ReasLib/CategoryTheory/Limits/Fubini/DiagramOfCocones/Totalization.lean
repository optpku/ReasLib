/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.ConeCategory

/-!
# Cocone totalization for Fubini diagrams

This module owns the functors that totalize cocones on row cocone points and,
under chosen row colimits, recover row cocone points from a cocone on the
uncurried diagram. The resulting equivalence is kept in the companion
`Equivalence` module.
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

/- Proof strategy: decompose `f` into its product components and combine row cocone
naturality, compatibility of `D.map`, and outer cocone naturality. -/

/- Proof strategy: reassociate the row leg and apply the cocone-morphism equation `α.w` at
`p.1`. -/

/- Proof strategy: apply cocone-morphism extensionality; both vertex maps are identities. -/

/- Proof strategy: apply cocone-morphism extensionality; both vertex maps are
`α.hom ≫ β.hom`. -/

end Implementation

/- Proof strategy: unfold `totalCocone`; its vertex is definitionally the outer vertex. -/

/- Proof strategy: unfold `totalCocone`; this is its defining component formula. -/

/- Proof strategy: unfold `totalCoconeFunctor` and `DiagramOfCocones.totalCocone`; the
object constructor keeps the outer cocone vertex unchanged. -/

/- Proof strategy: unfold the public functor and `D.totalCocone`; the component at
`p` is the displayed composite. -/

/- Proof strategy: unfold the public functor and `Implementation.totalCoconeMap`. -/

namespace Implementation

/- Proof strategy: use `IsColimit.hom_ext (hD i)`; after precomposition with row legs the
claim is `α.w`. -/

/- Proof strategy: apply cocone-morphism extensionality to the unchanged identity vertex map. -/

/- Proof strategy: apply cocone-morphism extensionality to the unchanged composite vertex map. -/

end Implementation

/- Proof strategy: unfold `coconePointsFunctor`; its object field is the canonical mathlib
construction `coconeOfCoconeUncurry hD`. -/

/- Proof strategy: unfold the public functor and `Implementation.coconePointsMap`. -/

end

end DiagramOfCocones

end CategoryTheory.Limits
