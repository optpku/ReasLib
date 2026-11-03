/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Locality
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 28.13.6

The Nagata specializations of affine-locality are owned by
`ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Locality`.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 28.13.6: a scheme is Nagata exactly when all affine-open section rings
are Nagata, equivalently when it has an affine cover by such rings or an open
cover by Nagata schemes; every open subscheme of a Nagata scheme is Nagata. -/

