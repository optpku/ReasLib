/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.Tensor

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

/- Lemma 33.44.5: on a proper curve over a field, tensoring a coherent module by a finite
locally free module of rank `n` changes Euler characteristic by the generic fiber rank times the
degree, plus `n` times the original Euler characteristic. -/

