/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Henselization

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 38.15.8: under Situation 38.15.1, existence of an impurity over a chosen
henselization, existence over an elementary étale neighbourhood, and existence over a
morphism quasi-finite at its special point are equivalent. -/

