/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.LocallyFiniteSum

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

/- Remark 42.19.6: rational equivalences between families of `k`-cycles carried by a locally
finite family of closed subsets combine into a rational equivalence between their locally finite
sums. -/

