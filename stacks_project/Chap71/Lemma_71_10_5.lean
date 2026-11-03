/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.SchemeComparison

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

universe u

/- Lemma 71.10.5: for a scheme representing an algebraic space whose weakly associated
points have codimension zero and which has finitely many irreducible components on compact
opens, the meromorphic-function algebra agrees with the associated Zariski algebra. -/

