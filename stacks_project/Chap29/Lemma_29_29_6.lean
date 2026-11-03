/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFormula
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 29.29.6: Let `f : X ⟶ Y` be a flat morphism of locally Noetherian schemes of
relative dimension `d`. For every `x : X`, the local dimension at `x` equals the local dimension
at `f x` plus `d`. -/

