/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiAffine.Invertible
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

universe u

/- Lemma 28.29.7: for a quasi-affine scheme `X`, an invertible `𝒪_X`-module `L`, a finite
set `E`, and an open `W` containing `E`, there is a global section of `L` whose nonvanishing open
is affine, contains `E`, and is contained in `W`. -/

