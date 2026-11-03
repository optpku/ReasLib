/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PurelyInseparable.Trace
import StacksCheckRecall

@[expose] public section

open Polynomial

universe u

/- Lemma 54.2.1: for an `R`-algebra homomorphism
`φ : R[x]/(x ^ p - a) →ₐ[R] R[y]/(y ^ p - b)`, the positive-characteristic trace maps
on relative Kähler differentials satisfy `Trₓ = Trᵧ ∘ dφ`. -/

