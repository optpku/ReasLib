/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge.Decomposition

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.SchemeOverField

universe u

/- Lemma 53.24.3: for a proper one-dimensional scheme with constant global functions and
at-worst-nodal singularities, every rational bridge becomes a finite disjoint union of rational
bridges after base change along any field extension. -/

