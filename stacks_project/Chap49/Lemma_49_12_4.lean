/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.NoetherPairing.LocalizedPresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Lemma 49.12.4: for a quasi-finite algebra presented by `n` equations in the
localization of `A[x₁, …, xₙ]` away from `h`, the relative dualizing module is
`B`-linearly equivalent to `B`, with the Jacobian determinant mapping to the trace element. -/

