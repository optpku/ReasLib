/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.Limit
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 44.2.2: if `X ⟶ S` is of finite presentation, then the degree-`d`
Hilbert functor `AlgebraicGeometry.Hilbert.functor X d` preserves directed affine
limits over `S`. -/

