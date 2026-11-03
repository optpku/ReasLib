/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Locality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/-!
# Lemma 28.4.3

The reusable affine-locality API is owned by
`ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Locality`.  This chapter
file remains a compatibility entry point for the textbook label.
-/

/- Lemma 28.4.3: an isomorphism-invariant local property of rings holds
locally on a scheme exactly when it holds on every affine open. -/

