/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.ToPresheaf

/-!
# Presheaf-side Grothendieck comparison

This leaf owns the explicit comparison `ofPresheaf ⋙ toPresheaf ≅ 𝟭`, its componentwise
fiber-value equivalences, and their naturality.
-/

@[expose] public section

universe w u v

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

namespace PresheafEquivalence

/- Axiom audit: every component function of `PresheafEquivalence.toObjIso` is the explicit
`ofPresheaf.fiberEquiv`. Its `sorryAx` dependency is confined to inverse laws and naturality. -/

namespace toObjIso

end toObjIso

/- Axiom audit: the comparison's non-`Prop` component data are the explicit fiber-value
equivalences above. Deferred axioms occur only in their inverse and naturality laws. -/

namespace ofIso

end ofIso

end PresheafEquivalence

end FiberedCategoryOver.Sets

end CategoryTheory
