/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.FiniteDescent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 53.18.3: if `X` is proper over a field `k` and has dimension at most one, and
`f : Y ⟶ X` is finite and restricts to a closed immersion over a dense open of `X`, then
`dim_k H¹(Y, 𝒪_Y) ≤ dim_k H¹(X, 𝒪_X)`. -/

