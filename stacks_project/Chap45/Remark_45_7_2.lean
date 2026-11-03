/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.ProductCompatibility
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w x

/- Pullback along the diagonal carries the product of the two projection pullbacks
to multiplication in the original algebra. -/

/- Remark 45.7.2: diagonal pullback of the cohomological exterior product is cup
multiplication; assuming pullback compatibility and the standard Chow product formulas,
cycle classes preserve intersection products exactly when they preserve exterior products. -/

