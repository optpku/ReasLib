/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.Completion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 33.21.2: for a locally algebraic scheme over a field, a separable
formal-power-series presentation of a completed stalk transports along a field extension to the
completed stalk at a base-change point when the two local rings have equal Krull dimension. -/

