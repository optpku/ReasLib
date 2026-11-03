/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular

@[expose] public section

open AlgebraicGeometry CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/-!
# Lemma 33.12.2 canonical recall

The reusable pointwise criteria are owned by
`AlgebraicGeometry.Scheme.Hom.IsGeometricallyRegularAt`.
-/

/- Lemma 33.12.2 (1): geometric regularity at a point is equivalent to regularity of every
stalk above it after every finite purely inseparable extension of the ground field. -/

/- Lemma 33.12.2 (2): geometric regularity at a point is equivalent to geometric regularity
over the ground field of the canonical stalk algebra. -/

