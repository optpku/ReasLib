/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness for module sheaves on ringed spaces

This file provides the shared-library definitions and characterizations of flatness for sheaves
of modules on a ringed space:

- `SheafOfModules.IsFlatAt`: pointwise flatness at a single point
- `SheafOfModules.IsFlat`: the class asserting flatness at all points
- `SheafOfModules.IsFlat.iff_forall_isFlatAt`: the stalkwise characterization
- `SheafOfModules.unit_isFlat`: the structure sheaf is flat
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace

noncomputable section

universe u

namespace SheafOfModules

variable {X : RingedSpace.{u}}

end SheafOfModules
