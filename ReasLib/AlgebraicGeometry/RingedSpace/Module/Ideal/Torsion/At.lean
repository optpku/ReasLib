/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Torsion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise ideal-torsion freeness

This file records the pointwise form of torsion freeness needed by local calculations.  It avoids
choosing a generator of a locally principal ideal and is weaker than requiring the entire torsion
sheaf to vanish.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}}

namespace IsRegularPrincipal

end IsRegularPrincipal

end AlgebraicGeometry.RingedSpace.IdealSheaf
