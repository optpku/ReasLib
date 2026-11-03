/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.BivariantClass.Restriction

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

/- Remark 42.33.5: restriction along a locally finite-type cartesian base-change square sends
a degree-`p` bivariant class to a degree-`p` bivariant class. -/

/- The cap action of a restriction is the original cap action on the pasted square. -/

/- Successive restrictions agree with restriction along the pasted cartesian square. -/

