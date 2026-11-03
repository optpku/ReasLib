/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Perfect
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients SheafOfModules

universe u

/- Remark 60.24.13 (Complete perfectness): over a `p`-adically complete
divided-power base with `p` nilpotent modulo the divided-power ideal, crystalline
cohomology of a finite locally free quasi-coherent crystal on a proper smooth
scheme over the closed fibre is perfect. -/

