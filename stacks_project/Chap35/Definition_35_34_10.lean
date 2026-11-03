/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity

open CategoryTheory

universe u

variable {S X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/-
Definition 35.34.10: For a morphism `f : X ⟶ S`, specialize the family-indexed
scheme descent data to `X i = X` and `f i = f` for `i : PUnit`. The canonical datum
attached to `U : Over S` has component `Over.pullback f U`, representing `X ×_S U`,
and a datum is effective exactly when it is isomorphic to one of these canonical data.
-/

