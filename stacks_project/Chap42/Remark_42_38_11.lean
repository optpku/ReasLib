/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.TopChern

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators DirectSum

noncomputable section

universe u

/- Remark 42.38.11 (1): if only finitely many rank loci are nonempty, their top Chern
classes assemble as a finite sum in ordinary Chow cohomology. -/

/- Remark 42.38.11 (2): without a finiteness assumption, the rankwise top Chern classes
assemble as a diagonal family in completed Chow cohomology. -/

