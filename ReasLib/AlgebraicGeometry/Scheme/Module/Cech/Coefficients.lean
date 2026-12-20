/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Coefficient ringed spaces for Čech complexes

For a morphism `f` from the ringed space of a scheme `X` to a ringed space
`Y`, `relativeSpace f` equips the topological space of `X` with the
inverse image of the structure sheaf of `Y`. Modules on this space and their
morphisms use the resulting base scalar action. The unit of the sheaf
inverse-image and direct-image adjunction supplies the structure-sheaf map
for the canonical morphism `relativeSpaceMap f` to `Y`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleCech

variable {X : _root_.AlgebraicGeometry.Scheme.{u}}

/-- The ringed space on `X` whose structure sheaf is the inverse image of the structure sheaf
along `f`. Its modules are coefficient modules whose maps need only be linear over the base. -/
abbrev relativeSpace {Y : RingedSpace.{u}} (f : X.toRingedSpace ⟶ Y) : RingedSpace.{u} :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj Y.sheaf).toRingedSpace

/-- The canonical morphism from the inverse-image coefficient ringed space to the base ringed
space. -/
noncomputable def relativeSpaceMap {Y : RingedSpace.{u}} (f : X.toRingedSpace ⟶ Y) :
    relativeSpace f ⟶ Y :=
  InducedCategory.homMk
    { base := f.hom.base
      c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.hom.base).unit.app
        Y.sheaf).hom }

end AlgebraicGeometry.Scheme.ModuleCech
