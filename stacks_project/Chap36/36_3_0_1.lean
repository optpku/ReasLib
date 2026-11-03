/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u w

variable (X : Scheme.{u})
variable [HasDerivedCategory.{w} X.Modules]

/- 36.3.0.1: the canonical functor
`D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)`. -/

