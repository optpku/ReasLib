/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.QCohStack.CardinalGeneration

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

universe u

variable (κ : Cardinal.{u}) (S : Scheme.{u}) [Fact (ℵ₀ ≤ κ)]

/- Remark 95.5.4: the fppf-stack conclusion for quasi-coherent sheaves locally generated
by at most an infinite cardinal is the relative stack `p κ S`. -/

