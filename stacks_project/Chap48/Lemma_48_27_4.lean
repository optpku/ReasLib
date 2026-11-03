/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.PerfectPairing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.27.4
For a proper morphism `f : X ⟶ Spec k` and a perfect complex `E` on `X`, the trace pairing
`Hⁱ(X, ω_X ⊗ᴸ Eᵛ) × H⁻ⁱ(X, E) ⟶ k` given by `t((1_ω ⊗ ε)(ξ ∪ η))` is perfect in every
degree `i`. -/

