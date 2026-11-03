/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Polynomial.LinearApproximation
import StacksCheckRecall

/-!
# Linear approximation of maps out of completed polynomial rings
-/

@[expose] public section

noncomputable section

universe u

open Algebra.NaiveCotangent.Adic

/- Remark 88.5.1 (Linear approximation): Let `I` be a finitely generated ideal of a
ring `A` and let `C` be an `I`-adically complete `A`-algebra. Given an `A`-algebra
map `ψ : polynomialCompletion A I ι →ₐ[A] C` (the algebraic packaging of a continuous
map out of `A[x_ι]^∧` into an `I`-adically complete algebra, cf. Formal Spaces,
Remark 87.28.1) and a tuple `δ : ι → C`, the shifted map `aevalShift ψ δ` sending
`X I i` to `ψ (X I i) + δ i` satisfies
`aevalShift ψ δ g = ψ g + ∑ i, ψ (pderiv I i g) * δ i + ξ`
with remainder `ξ ∈ (Ideal.span (Set.range δ)) ^ 2`. -/

/- The first-order expansion of `aevalShift` as an equality in
`C ⧸ (Ideal.span (Set.range δ)) ^ 2`. -/

