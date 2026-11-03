/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement.PrincipalCompletion
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 52.13.2: let `U = Spec A ∖ V(𝔞)`. If `f ∈ 𝔞`, `M` is finite,
`A` is `(f)`-adically complete, and a power of `f` annihilates every
`H^j_𝔞(M)` for `j ≤ s + 1`, then for every `i < s` the canonical map from
`H^i(U, M̃)` to the inverse limit of `H^i(U, (M ⧸ f ^ (n + 1) M)̃)` is bijective. -/

