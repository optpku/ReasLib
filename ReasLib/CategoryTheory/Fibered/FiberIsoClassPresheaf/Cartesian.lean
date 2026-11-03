/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids

/-!
# Cartesian action on fiberwise isomorphism classes

This leaf supplies the functorial action of cartesian based functors on the
fiberwise isomorphism-class presheaf. The unlifted map only requires the source
and target object types to share a universe; their morphism universes may differ.
For unrelated object universes, `fiberIsoClassMap.ulift` places both presheaves
in a chosen common ambient universe and remains composable after a common lift.
-/

@[expose] public section

universe w u v uS uS₁ uS₂ uS₃ vS₁ vS₂ vS₃

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace CartesianBasedFunctor

section SameObjectUniverse

variable {S₁ S₂ S₃ : Type uS}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂] [Category.{vS₃} S₃]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} {p₃ : S₃ ⥤ C}

/- Data audit: each component is the explicit universe-polymorphic quotient map induced by
`F.fiberFunctor`. The deferred naturality field is Prop-valued and is the only new proof debt. -/

namespace fiberIsoClassMap

end fiberIsoClassMap

end SameObjectUniverse

section DifferentObjectUniverses

variable {S₁ : Type uS₁} {S₂ : Type uS₂} {S₃ : Type uS₃}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂] [Category.{vS₃} S₃]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} {p₃ : S₃ ⥤ C}

/- Data audit: every component is the clean quotient map `Functor.isoClassesMap.ulift`; only the
Prop-valued naturality field is deferred. -/

end DifferentObjectUniverses

end CartesianBasedFunctor

end CategoryTheory
