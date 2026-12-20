/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Thickenings of schemes

A thickening is a closed immersion that is surjective on points. A finite-order
thickening has nilpotent defining ideal sheaf, and an `n`th-order thickening
requires its `(n + 1)`st power to vanish. In particular, the defining ideal
sheaf of a first-order thickening is square-zero.

`Thickening` bundles these surjective closed immersions into a category with
commutative squares as morphisms. `Thickening.Over S` is the corresponding
category for schemes over a fixed base `S`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme morphism is a thickening if it is a closed immersion and is surjective on
underlying points. -/
class IsThickening {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop
    extends IsClosedImmersion f, Surjective f

/-- A finite-order thickening is a closed immersion whose kernel ideal sheaf is nilpotent. -/
class IsFiniteOrderThickening {X X' : Scheme.{u}} (i : X ⟶ X') : Prop where
  /-- The defining morphism is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i
  /-- The ideal sheaf defining the closed subscheme is nilpotent. -/
  ker_isNilpotent : IsNilpotent i.ker

/-- An `n`th-order thickening is a closed immersion whose kernel ideal sheaf has
`(n + 1)`st power zero. -/
class IsNthOrderThickening (n : ℕ) {X X' : Scheme.{u}} (i : X ⟶ X') : Prop
    extends IsFiniteOrderThickening i where
  /-- The `(n + 1)`st power of the defining ideal sheaf vanishes. -/
  ker_pow_succ : i.ker ^ (n + 1) = 0

/-- A first-order thickening is a `1`st-order thickening. -/
abbrev IsFirstOrderThickening {X X' : Scheme.{u}} (i : X ⟶ X') : Prop :=
  IsNthOrderThickening 1 i

/-- The category of thickenings, with commutative squares as morphisms. -/
abbrev Thickening :=
  MorphismProperty.Arrow (@IsThickening : MorphismProperty Scheme.{u}) ⊤ ⊤

namespace Thickening

/-- Construct a bundled thickening from a scheme morphism carrying the thickening property. -/
def of {X X' : Scheme.{u}} (i : X ⟶ X') [IsThickening i] : Thickening.{u} :=
  MorphismProperty.Arrow.mk i (inferInstance : IsThickening i)

/-- Construct a morphism of thickenings from its maps on the closed subschemes and ambient
schemes, together with their commutative-square equation. -/
def homMk {T U : Thickening.{u}} (f : T.left ⟶ U.left) (f' : T.right ⟶ U.right)
    (w : f ≫ U.hom = T.hom ≫ f') : T ⟶ U :=
  MorphismProperty.Arrow.homMk f f' w

namespace Hom

end Hom

/-- The category of thickenings between schemes over a fixed base scheme `S`. -/
abbrev Over (S : Scheme.{u}) :=
  MorphismProperty.Arrow
    (MorphismProperty.inverseImage (@IsThickening : MorphismProperty Scheme.{u})
      (CategoryTheory.Over.forget S)) ⊤ ⊤

namespace Over

end Over

end Thickening

end AlgebraicGeometry
