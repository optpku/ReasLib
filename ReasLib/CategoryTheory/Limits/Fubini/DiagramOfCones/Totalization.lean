/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.ConeCategory

/-!
# Cone totalization for Fubini diagrams

This module owns the functors that totalize cones on row cone points and,
under chosen row limits, recover row cone points from a cone on the uncurried
diagram. The resulting equivalence is kept in the companion `Equivalence`
module.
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

/- Proof strategy: decompose `f` into its product components and combine outer cone
naturality, compatibility of `D.map`, and row cone naturality. -/

/- Proof strategy: reassociate the outer leg and apply the cone-morphism equation `α.w` at
`p.1`. -/

/- Proof strategy: apply cone-morphism extensionality; both vertex maps are identities. -/

/- Proof strategy: apply cone-morphism extensionality; both vertex maps are
`α.hom ≫ β.hom`. -/

end Implementation

/- Proof strategy: unfold `totalCone`; its vertex is definitionally the outer vertex. -/

/- Proof strategy: unfold `totalCone`; this is its defining component formula. -/

/- Proof strategy: unfold `totalConeFunctor` and `DiagramOfCones.totalCone`; the object
constructor keeps the outer cone vertex unchanged. -/

/- Proof strategy: unfold the public functor and `D.totalCone`; the component at
`p` is the displayed composite. -/

/- Proof strategy: unfold the public functor and `Implementation.totalConeMap`. -/

namespace Implementation

/- Proof strategy: use `IsLimit.hom_ext (hD i)`; after postcomposition with row legs the claim
is `α.w`. -/

/- Proof strategy: apply cone-morphism extensionality to the unchanged identity vertex map. -/

/- Proof strategy: apply cone-morphism extensionality to the unchanged composite vertex map. -/

end Implementation

/- Proof strategy: unfold `conePointsFunctor`; its object field is the canonical mathlib
construction `coneOfConeUncurry hD`. -/

/- Proof strategy: unfold the public functor and `Implementation.conePointsMap`. -/

end

end DiagramOfCones

end CategoryTheory.Limits
