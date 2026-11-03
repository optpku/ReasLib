/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Boundedness

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Crystalline SheafOfModules

universe u v

/- Remark 60.24.7 (Specific boundedness) (1): crystalline cohomology vanishes above the
sum of the source dimension and the relative embedding-dimension bound. -/

/- Remark 60.24.7 (Specific boundedness) (2): for a separated source covered by `q`
affines, crystalline cohomology vanishes above `q + e`. -/

