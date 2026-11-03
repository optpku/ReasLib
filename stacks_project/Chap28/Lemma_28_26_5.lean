/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Tensor

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 28.26.5: if `L` and `M` are invertible `𝒪_X`-modules, `L` is ample, and the
nonvanishing opens of positive tensor powers of `M` cover `X`, then `L ⊗ M` is ample. -/

