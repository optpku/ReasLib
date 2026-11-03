/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.NumberTheory.Padics.SqrtT
import StacksCheckRecall

/-!
# Example [Stacks 0HA0]

Without residue-field separability, the mod-square description of wild inertia
in Lemma 09EE (6) can fail. The mixed-characteristic quadratic
`A = ℤ_[2][t]_{(2)}`, `B = A[x] / (x ^ 2 - t)` is a counterexample.
-/

@[expose] public section

/- Example [Stacks 0HA0] (1) The equality in Lemma 09EE (6) is false without
the hypothesis that `κ(m)` is separable over the residue field of `A`: on the
quadratic `B = A[x] / (x ^ 2 - t)` over `A = ℤ_[2][t]_{(2)}`, mod-square inertia
is a proper subgroup of wild inertia. -/

/- Example [Stacks 0HA0] (2) In the extension `B = A[x] / (x ^ 2 - t)`, one has
`σ(x) = -x = x - 2 * x` and the element `2 * x` does not lie in `m ^ 2`. -/

