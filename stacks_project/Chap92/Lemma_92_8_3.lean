/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Vanishing
import StacksCheckRecall

/-!
# Bootstrap vanishing of the cotangent complex

If `Tor^A_i(B, B) = 0` for `i > 0` and `L_{B/B ⊗[A] B} = 0`, then
`L_{B/A} = 0` in `D(B)`.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 92.8.3. Let `A → B` be a ring map such that `Tor^A_i(B, B) = 0` for `i > 0`
and such that `L_{B/B ⊗[A] B} = 0`. Then `L_{B/A} = 0` in `D(B)`. -/

