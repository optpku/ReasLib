/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject

/-!
# Second-order ideal subobjects on ringed spaces

This module re-exports ideal sheaves on ringed spaces, viewed as subobjects of the structure
sheaf as a module over itself. It also re-exports the ideal-power quotient API for sheaves of
modules and Mathlib's short exactness API for short complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
