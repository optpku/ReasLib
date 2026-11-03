/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action.HomologicalComplex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise monic ideal actions on ringed-space complexes

This file fixes the opens site and structure sheaf determined by a ringed space.  It is the
typeclass-facing bridge through which downstream declarations can write
`IdealSheaf.IsActionMono.Complex I K` without rebuilding hidden site parameters.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.RingedSpace.IdealSheaf

variable {X : RingedSpace.{u}} {ι : Type v}

namespace IsActionMono

end IsActionMono

end AlgebraicGeometry.RingedSpace.IdealSheaf
