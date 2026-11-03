/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.ConnectedComponents
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 33.7.4: if `X` and `Y` are schemes over a field `k` and `X` is geometrically connected
over `k`, then the second projection `X ×[Spec k] Y ⟶ Y` induces a bijection on connected
components. -/

