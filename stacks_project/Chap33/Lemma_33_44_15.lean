/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.Ample

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.44.15: let `k` be a field, let `X` be a proper scheme of dimension `≤ 1` over `k`,
and let `ℒ` be an invertible `𝒪_X`-module. Then `ℒ` is ample if and only if its restriction to
every one-dimensional irreducible component has positive degree. -/

