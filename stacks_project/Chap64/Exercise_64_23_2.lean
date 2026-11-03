/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Analysis.SpecialFunctions.Complex.Arg
import StacksCheckRecall

universe u

/- Exercise 64.23.2: let `α : ι → ℂ` be a finite family of complex numbers.
Then for any conic sector containing the positive real axis of the form
`C_ε = {z | |arg z| < ε}` with `0 < ε` (equivalently `arg ⁻¹' Ioo (-ε) ε`),
there exists an integer `k ≥ 1` such that `α i ^ k ∈ C_ε` for every `i`. -/

