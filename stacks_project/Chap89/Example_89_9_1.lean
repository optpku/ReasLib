/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.PhamBrieskorn.Localization
import StacksCheckRecall

universe u

/- Example 89.9.1: Let `k` be a field. The ring
`A = k[x, y, z] ⧸ (x ^ r + y ^ s + z ^ t)` is a UFD for pairwise coprime
exponents `r`, `s`, `t`. -/

