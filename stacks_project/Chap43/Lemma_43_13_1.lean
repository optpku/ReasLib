/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension
import ReasLib.AlgebraicGeometry.Scheme.Variety.Product
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable (X Y : SchemeOverField ℂ) [Variety X] [Variety Y]

/- Lemma 43.13.1 (1): the fibre product over `Spec ℂ` of two complex varieties is a
variety. -/

/- Lemma 43.13.1 (2): the topological Krull dimension of the fibre product over `Spec ℂ`
of two complex varieties is the sum of their dimensions. -/

