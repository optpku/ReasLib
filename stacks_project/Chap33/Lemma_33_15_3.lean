/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.QuasiProjective

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 33.15.3: quasi-projectivity over a field descends along an arbitrary extension of the
ground field. -/

