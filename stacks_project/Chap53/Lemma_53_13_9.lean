/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ClosedPoint

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

/- Lemma 53.13.9: for a smooth proper curve `X` over a field with constant global
functions and genus `g ≥ 2`, there is a closed point whose separable residue field has
degree at most `2 * g - 2`. -/

