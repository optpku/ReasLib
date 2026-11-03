/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FiniteFreeRetract
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-free retracts on locally ringed spaces

Local rings turn finite projective stalks into finite free modules.  Consequently, on a
locally ringed space the generic local finite-free-retract predicate agrees with finite local
freeness, and finite locally free module sheaves are closed under categorical retracts.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace SheafOfModules.RingedSite.FiniteFreeRetract

variable {X : LocallyRingedSpace.{u}}

end SheafOfModules.RingedSite.FiniteFreeRetract

namespace SheafOfModules.IsFiniteLocallyFree

variable {X : LocallyRingedSpace.{u}}

end SheafOfModules.IsFiniteLocallyFree
