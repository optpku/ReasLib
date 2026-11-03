/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.IteratedRelative

@[expose] public section

/-!
# Remark 33.36.11 compatibility entry point

The iterated absolute Frobenius, Frobenius-power twists, iterated relative
Frobenius maps, their composition formulas, and their naturality API are owned
by `ReasLib.AlgebraicGeometry.Scheme.Frobenius.IteratedRelative`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Remark 33.36.11: the iterated relative Frobenius is the composite of the
Frobenius-power twists of the original relative Frobenius. -/

