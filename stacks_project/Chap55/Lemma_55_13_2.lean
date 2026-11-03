/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Model.Numerical

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 55.13.2 (1): In Situation 55.9.3, normalized component degrees descend uniquely to
the Picard group of the associated numerical type. -/

/- Lemma 55.13.2 (2): The kernel consists of restrictions of model classes of zero degree on
every indexed special-fibre component. -/

