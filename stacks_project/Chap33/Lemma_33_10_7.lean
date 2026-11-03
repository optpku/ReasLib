/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 33.10.7: for a proper geometrically normal scheme `X` over a field `k`, bijectivity of
the canonical map `k → Γ(X, 𝒪_X)`, geometric connectedness, geometric irreducibility, and
geometric integrality are equivalent. -/

