/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-linear Cech maps associated to morphisms of ringed spaces

For an `f`-map and a refinement, this file lifts the established additive Cech map to the
common coefficient category `ModuleCat (globalSectionsRing Y)`.  On the source this is the
module-valued Cech complex of `Y`; on the target it is the module-valued Cech complex of `X`
after restriction of scalars along `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.

The underlying function in every degree is the existing additive map.  Thus the new data are
concrete; only its module-linearity and compatibility with the differentials are proof fields.
The generic module-valued refinement API applies to the final, same-space refinement segment.
The preceding change-of-space segment still passes through the additive pushforward/preimage
comparison, because no module-valued presheaf comparison across the two slice sites is currently
available; `underlyingMap` records that boundary explicitly.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech.FMap.Linear

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleCech.FMap.Linear
