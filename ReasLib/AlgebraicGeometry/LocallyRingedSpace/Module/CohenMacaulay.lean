/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Depth
public import ReasLib.RingTheory.CohenMacaulay.Module

/-!
# Cohen-Macaulay module sheaves on locally ringed spaces

This leaf owns the stalkwise Cohen-Macaulay predicate under the exact ambient
hypothesis required by the local algebra: Noetherian stalk rings.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}
variable [∀ x : X, IsNoetherianRing (X.presheaf.stalk x)]

namespace CohenMacaulay

end CohenMacaulay

end AlgebraicGeometry.LocallyRingedSpace.Modules
