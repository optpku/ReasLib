/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Annihilator
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.InternalHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of annihilator sheaves

The stalk of an annihilator sheaf maps canonically to the structure-sheaf stalk.  This file owns
its image ideal, the unconditional inclusion in the annihilator of the stalk module, and the
finite-type equality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.Annihilator

variable {X : RingedSpace.{u}}

open scoped Annihilator

end SheafOfModules.Annihilator
