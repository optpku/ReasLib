/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 33.9.5: for a proper geometrically reduced scheme `X` over a field `k`, the canonical
map `k → Γ(X, ⊤)` is bijective if and only if `X` is geometrically connected over `k`. -/

