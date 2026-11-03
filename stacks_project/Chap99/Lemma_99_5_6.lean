/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.LimitPreserving

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits CategoryTheory.Functor.Fiber
open AlgebraicGeometry.AlgebraicSpace.CohStack

universe u

/- Lemma 99.5.6: if `f : X ⟶ B` is of finite presentation and `B ⟶ S` is
locally of finite presentation, the coherent-sheaf fibration is limit preserving. -/

