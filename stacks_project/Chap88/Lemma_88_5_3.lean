/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigSmooth.NoetherianLifting
import StacksCheckRecall

/-!
# Lifting maps using associated-graded size bounds

If `B` is topologically of finite type, `I ^ c` annihilates `Ext¹` of
`NL_{B/A}^∧`, and `C` is a Noetherian `I`-adically complete `A`-algebra,
then any map `B →ₐ[A] C ⧸ I ^ n C` with `n` large enough relative to
`d(Gr_I(C))` and `q(Gr_I(C))` lifts to `C` up to congruence modulo
`I ^ (n - (d + 1) * c) C`.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry.IsBlowup

/- Lemma 88.5.3: Assume given an integer `c ≥ 0`, an ideal `I` of a
Noetherian ring `A`, `B` in (88.2.0.2) for `(A, I)` such that `I ^ c`
annihilates `Ext¹_B(NL_{B/A}^∧, N)` for any `B`-module `N`, and a
Noetherian `I`-adically complete `A`-algebra `C`. Write `d = d(Gr_I(C))`
and `q0 = q(Gr_I(C))` for the associated-graded invariants of Local
Cohomology, Section 51.22. Let
`n ≥ max (q0 + (d + 1) * c) (2 * (d + 1) * c + 1)`, and let
`ψn : B →ₐ[A] C ⧸ I ^ n C` be an `A`-algebra homomorphism. Then there
exists a map `φ : B →ₐ[A] C` of `A`-algebras such that `ψn` and `φ`
agree as maps into `C ⧸ I ^ (n - (d + 1) * c) C`. -/

