/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Correspondence.Monoidal

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 45.3.8: the projection-pullback/intersection tensor product on degree-zero
correspondences makes the category of smooth projective schemes over `k` symmetric monoidal,
with tensor unit represented by `Spec(k)`. -/

/- The concrete monoidal instance uses `Spec(k)` over itself as its tensor unit. -/

