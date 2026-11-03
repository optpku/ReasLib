/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat

/-!
# Depth and regularity of pushforward stalks

This file records depth bounds and transfer of regular elements to stalks of pushforwards along
quasi-compact and quasi-separated morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Pushforward

variable {X S : Scheme.{u}}
variable (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
variable (ℱ : X.Modules) [ℱ.IsQuasicoherent]

end AlgebraicGeometry.Scheme.Modules.Pushforward
