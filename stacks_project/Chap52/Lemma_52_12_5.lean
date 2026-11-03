/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open localCohomology

universe u

/- Lemma 52.12.5: let `U = Spec A ∖ V(𝔞)`. If `f ∈ 𝔞`, `M` is finite,
`A` is `(f)`-adically complete, multiplication by `f` on `M` is injective, and
`H¹_𝔞(M / fM)` is finite, then the canonical map from the colimit of sections
over neighborhoods of `U ∩ V(f)` to the positive quotient-section inverse limit
is bijective. -/

