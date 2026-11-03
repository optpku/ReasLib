/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.PPowerLimit

open AlgebraicGeometry CategoryTheory Opposite CrystallineModuleSheaf
open AlgebraicGeometry.Scheme.Crystalline
open AlgebraicGeometry.Scheme.Crystalline.PPower

universe u

/- Remark 60.24.10 (Rlim): crystalline cohomology of any module sheaf is the derived
inverse limit of its restrictions to the sufficiently large prime-power quotient bases. -/

