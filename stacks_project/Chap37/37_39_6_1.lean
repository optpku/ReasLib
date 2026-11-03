/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.PolynomialResolution
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct

universe u v w

/- 37.39.6.1: after base change to a Noetherian `C`-algebra `Rhat`, a finite-type
`C`-algebra `B` admits an exact finite free resolution over a polynomial ring ending in
`B ⊗[C] Rhat`. -/

