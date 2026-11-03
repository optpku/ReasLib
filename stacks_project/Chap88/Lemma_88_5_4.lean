/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigSmooth.Lifting
import StacksCheckRecall

/-!
# Lifting maps along a principal adic filtration

If `I = (a)` is principal, `B` is topologically of finite type, `a^c` annihilates
`Ext¹` of `NL_{B/A}^∧`, and `a` is a nonzerodivisor on an `I`-adically complete
algebra `C`, then any map `B →ₐ[A] C ⧸ a^n C` with `n > 2c` lifts to `C` up to
congruence modulo `a^{n-c} C`.
-/

@[expose] public section

universe u

/- Lemma 88.5.4: Let `I = (a)` be a principal ideal of a Noetherian ring `A`.
Let `B` be an object of (88.2.0.2). Assume given an integer `c ≥ 0` such that
`Ext¹_B(NL_{B/A}^∧, N)` is annihilated by `a^c` for all `B`-modules `N`. Let
`C` be an `I`-adically complete `A`-algebra such that `a` is a nonzerodivisor
on `C`. Let `n > 2c`. For any `A`-algebra map `ψn : B →ₐ[A] C ⧸ a^n C` there
exists an `A`-algebra map `φ : B →ₐ[A] C` such that `ψn` and `φ` agree as maps
into `C ⧸ a^{n-c} C`. -/

