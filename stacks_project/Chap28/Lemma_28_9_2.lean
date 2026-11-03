/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Regular
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 28.9.2 (1): a scheme `X` is regular if and only if `X` is locally Noetherian and every
local ring `X.presheaf.stalk x` is a regular local ring. -/

/- Lemma 28.9.2 (2): a scheme `X` is regular if and only if `X` is locally Noetherian and every
closed point `x ∈ X` has regular local ring `X.presheaf.stalk x`. -/

