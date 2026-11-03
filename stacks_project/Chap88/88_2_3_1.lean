/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicAlgebraSystem.BaseChange
import StacksCheckRecall

@[expose] public section

universe u

/- 88.2.3.1: given a ring map `φ : A₁ →+* A₂` and ideals `Iᵢ` with
`φ(I₁ ^ c) ⊆ I₂` for some `c ≥ 1`, there is a base-change functor
`C₁ ⥤ C₂` sending `(B n)` to
`B (c * n) ⊗[A₁ ⧸ I₁ ^ (c * n)] (A₂ ⧸ I₂ ^ n)`. -/

