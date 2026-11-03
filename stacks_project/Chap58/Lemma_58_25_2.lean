/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.PrincipalQuotientPurity
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.PuncturedSpectrum
open IsLocalRing

noncomputable section

universe u

/- Lemma 58.25.2: Let `(A, m)` be a Noetherian local ring and let `f ∈ m`.
Assume `A` is `f`-adically complete, `f` is a nonzerodivisor,
`H¹_m(A/fA)` and `H²_m(A/fA)` are finite `A`-modules, purity holds for
`(A_f)_p` for every maximal ideal `p` of `A_f`, and purity holds for `A`.
Then purity holds for `A/fA`. -/

