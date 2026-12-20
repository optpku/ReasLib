/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition

/-!
# Closed immersions over the base in bivariant intersection theory

A closed immersion `i : Z ⟶ X` into a scheme over `S` makes `Z` a
scheme over `S` by composition. The instance in this module records that
the underlying map of the induced slice morphism `Over.homMk i` is a
closed immersion.
-/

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
