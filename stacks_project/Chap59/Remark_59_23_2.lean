/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.ConstantGroup
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory MonObj MonoidalCategory

universe u

/- Remark 59.23.2: the constant group sheaf is described by locally constant
sections, represented by the constant group scheme, and agrees with the selected
standard-topology sheafification on the big and small sites. -/

