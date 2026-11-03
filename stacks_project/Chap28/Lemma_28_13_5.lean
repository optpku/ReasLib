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
# Lemma 28.13.5

The universally Japanese specializations of affine-locality are owned by
`ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Locality`.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 28.13.5

For a scheme `X`, universal Japanese-ness is equivalent to the corresponding
condition on every affine open section ring.
-/

