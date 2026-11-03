/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Etale

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 38.15.5: under Situation 38.15.1, if an impurity of `F` above `s` has
a base-change morphism finite type and quasi-finite at its special point, then `F` has
an impurity above `s` whose pointed base change is an elementary étale neighbourhood. -/

