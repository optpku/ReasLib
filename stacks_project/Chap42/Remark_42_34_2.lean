/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction

open AlgebraicGeometry CategoryTheory

universe u

/- Remark 42.34.2: restriction along `f : X ⟶ Y` induces the canonical
contravariant `ℤ`-algebra map `A⁎(Y) → A⁎(X)`, often written `f⁎`. -/

