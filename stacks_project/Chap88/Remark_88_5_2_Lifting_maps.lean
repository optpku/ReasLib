/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Lifting
import StacksCheckRecall

universe u

open Algebra.NaiveCotangent.Adic

/- Remark 88.5.2 (Lifting maps): Let `A` be a Noetherian ring and `I ⊂ A` an
ideal. Let `B` be an object of (88.2.0.2) and let `C` be an `I`-adically complete
`A`-algebra. Given a completed presentation `P` of `B`, a map
`ψn : B →ₐ[A] C ⧸ I^n C`, a lift `ψ` of `ψn` to `A[x_ι]^∧`, and integers
`n > n' > n/2`, if the obstruction class `o(ψn)` maps to zero in
`Ext¹_B(NL_{B/A}^∧, I^{n'} C / I^{2n'} C)`, then there is an `A`-algebra map
`ψ'_{2n'} : B →ₐ[A] C ⧸ I^{2n'} C` agreeing with `ψn` as maps into
`C ⧸ I^{n'} C`. -/

/- The equal-index case lifts the original residue map without a strict size condition. -/

