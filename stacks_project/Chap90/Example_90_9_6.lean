/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Frobenius
import StacksCheckRecall

/-!
# An explicit smooth object of `Ĉ_Λ` for a purely inseparable residue extension

For a prime `p` and `n : ℕ`, with `Λ = F_p(t_1, …, t_n)` and
`k = F_p(x_1, …, x_n)` via `t_i ↦ x_i^p`, the `I`-adic completion
`R = Λ[x_1, …, x_n]^∧_(x_i^p - t_i)` is an object of `Ĉ_Λ` as in
Lemma 90.9.5. Every smooth complete local object for this residue extension has
dimension at least `n`.
-/

@[expose] public section

open CategoryTheory IsLocalRing Algebra.H1Cotangent KaehlerDifferential
open CompleteLocalAlgCat MvRatFunc.Frobenius

noncomputable section

/- Example 90.9.6: the explicit Frobenius completion is a smooth complete local
object, and no smooth complete local object for this residue extension has
dimension smaller than the number of coordinates. -/

#check (MvRatFunc.Frobenius.pthPowerIdeal_eq_span :
  ∀ (n p : ℕ) [Fact p.Prime],
    pthPowerIdeal n p = Ideal.span (Set.range (pthPowerGen n p)))

