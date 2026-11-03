/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Limits.Fubini.DiagramOfCones.Equivalence

/-!
# Limit Fubini totalization and existence

This leaf transports limit universal properties through cone totalization and specializes the
construction to product-indexed diagrams.  Canonical comparison isomorphisms and their component
formulas live in the `Comparison` and `Computations` leaves.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits

open CategoryTheory Functor

variable {I : Type u₁} [Category.{v₁} I]
variable {J : Type u₂} [Category.{v₂} J]
variable {C : Type u₃} [Category.{v₃} C]

namespace DiagramOfCones

variable {F : I ⥤ J ⥤ C} (D : DiagramOfCones F)

/- Proof strategy: transport cone terminality along `D.coneEquivalence hD`; its forward functor
is `D.totalConeFunctor`. -/

/- Proof strategy: reflect cone terminality along the forward functor of
`D.coneEquivalence hD`. -/

/- Proof strategy: unpack a `HasLimit` witness in each direction; use `D.totalConeFunctor` and
`D.conePointsFunctor hD`, together with `IsLimit.totalCone` and `IsLimit.ofTotalCone`, to
transport universal properties. -/

variable {M : I × J ⥤ C} (D : DiagramOfCones (curry.obj M))

/- Proof strategy: transport cone terminality along `D.curryEquivalence hD`, whose
forward functor is the public curry totalization functor. -/

/- Proof strategy: reflect cone terminality along the forward functor of
`D.curryEquivalence hD`. -/

/- Proof strategy: compose `hasLimit_iff_uncurry hD` with invariance of `HasLimit`
under the diagram isomorphism `(currying.symm.unitIso).app M`; this identifies
`uncurry.obj (curry.obj M)` with `M`. -/

end DiagramOfCones

end CategoryTheory.Limits
