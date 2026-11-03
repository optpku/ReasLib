/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Impurity.Henselization
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules.Impurity

universe u

/- Lemma 77.2.5: in Situation 77.2.1, impurity existence over the strict
henselization, failure of specialization into the closed fibre for some relative
associated point, existence over an étale neighbourhood, and existence over a
morphism quasi-finite at the special point are equivalent.

Authorized correction of the printed source: condition (2) lost a negation.
It means that some relative associated point does not specialize to any point
of the closed fibre, as required by the definition of an impurity. -/

