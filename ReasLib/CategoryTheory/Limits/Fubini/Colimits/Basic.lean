/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Limits.Fubini.DiagramOfCocones.Equivalence

/-!
# Colimit Fubini totalization and existence

This leaf transports colimit universal properties through cocone totalization and specializes
the construction to product-indexed diagrams.  Canonical comparison isomorphisms and their
component formulas live in the `Comparison` and `Computations` leaves.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits

open CategoryTheory Functor

variable {I : Type u₁} [Category.{v₁} I]
variable {J : Type u₂} [Category.{v₂} J]
variable {C : Type u₃} [Category.{v₃} C]

namespace DiagramOfCocones

variable {F : I ⥤ J ⥤ C} (D : DiagramOfCocones F)

/- Proof strategy: transport cocone initiality along `D.coconeEquivalence hD`; its forward
functor is `D.totalCoconeFunctor`. -/

/- Proof strategy: reflect cocone initiality along the forward functor of
`D.coconeEquivalence hD`. -/

/- Proof strategy: unpack a `HasColimit` witness in each direction; use
`D.totalCoconeFunctor` and `D.coconePointsFunctor hD`, together with
`IsColimit.totalCocone` and `IsColimit.ofTotalCocone`, to transport universal properties. -/

variable {M : I × J ⥤ C} (D : DiagramOfCocones (curry.obj M))

/- Proof strategy: transport cocone initiality along
`D.curryEquivalence hD`, whose forward functor is the public curry totalization
functor. -/

/- Proof strategy: reflect cocone initiality along the forward functor of
`D.curryEquivalence hD`. -/

/- Proof strategy: compose `hasColimit_iff_uncurry hD` with invariance of
`HasColimit` under the diagram isomorphism `(currying.symm.unitIso).app M`; this identifies
`uncurry.obj (curry.obj M)` with `M`. -/

end DiagramOfCocones

end CategoryTheory.Limits
