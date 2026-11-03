/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FormalBranches.Multiplicity

import StacksCheckRecall

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Bicategory

universe u

/- Definition 107.4.1. For an algebraic stack locally of finite type over a
locally Noetherian scheme, formal branches through a finite type field-valued
point are the irreducible components of any marked versal ring, identified
across choices by residue-point-compatible power-series comparisons. -/

