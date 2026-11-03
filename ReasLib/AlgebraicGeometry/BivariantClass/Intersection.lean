/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- The canonical morphism over `S` induced by a closed immersion into the underlying
scheme of an over-object is again a closed immersion on underlying schemes. -/
instance instIsClosedImmersionHomMk
    {S : Scheme.{u}} {X : Over S} {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i] :
    IsClosedImmersion
      (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X).left := ‹IsClosedImmersion i›

end AlgebraicGeometry.BivariantClass
