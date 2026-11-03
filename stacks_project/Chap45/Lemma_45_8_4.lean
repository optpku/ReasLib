/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FieldExtension.AlgebraicPullback

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ChowGroup.FieldExtension

/- Lemma 45.8.4: for an algebraic field extension `K / k` and a finite-type `k`-scheme `X`,
the kernel of the map `CH_i(X) → CH_i(X_K)` is torsion. -/

