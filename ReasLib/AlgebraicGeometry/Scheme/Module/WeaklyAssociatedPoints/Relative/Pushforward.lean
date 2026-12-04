/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Relative
import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly associated points, fibers, and pushforward

This module re-exports the weakly associated point interface together with
scheme-theoretic fibers, pushforward of quasi-coherent modules, and finite morphisms.
These imports provide the setting for comparing modules on fibers with their
pushforwards.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Z S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
