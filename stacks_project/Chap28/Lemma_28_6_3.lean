/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Jacobson
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 28.6.3: a scheme is Jacobson exactly when it is locally Jacobson, when every affine-open
section ring is Jacobson, when this holds on one affine open cover, or when it has an open cover by
Jacobson open subschemes. -/

