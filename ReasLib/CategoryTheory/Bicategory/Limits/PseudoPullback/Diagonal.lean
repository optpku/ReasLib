/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Diagonal cones for bicategorical pseudo-pullbacks

The diagonal cone on a `1`-morphism is the canonical cone with two identity legs. It is the
source object for relative-diagonal constructions in any bicategory admitting the relevant
pseudo-pullback.
-/

@[expose] public section

open CategoryTheory
open Bicategory

universe uB vB wB

namespace CategoryTheory.Bicategory.PseudoPullbackCone

variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- The diagonal cone on a `1`-morphism `F : x ⟶ y` in an arbitrary bicategory. Both legs are
the identity of `x`; its universal lift is the relative diagonal of `F`. -/
def diagonal {x y : B} (F : x ⟶ y) : PseudoPullbackCone F F where
  pt := x
  fst := 𝟙 x
  snd := 𝟙 x
  iso := Iso.refl _

/- Data audit (mathlib 4.32): `diagonal` reports only `propext`, `Classical.choice`, and
`Quot.sound`. Its apex, identity legs, and identity comparison are explicit and do not depend
on `sorryAx`. -/

end CategoryTheory.Bicategory.PseudoPullbackCone
