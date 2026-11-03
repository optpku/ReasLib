/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution.SmoothCurveModel

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

/- Lemma 55.8.3 (1): a flat finite-type model of a smooth curve over the fraction field
of a discrete valuation ring admits a resolution of singularities. -/

/- Lemma 55.8.3 (2): every resolution of a flat finite-type model of a smooth curve is again a
model of that curve via its composite structural morphism. -/

