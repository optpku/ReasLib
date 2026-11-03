/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Spectrum.Prime.ResidueFieldTensor

/-!
# Off-diagonal residue-field tensors meeting the diagonal
-/

@[expose] public section

universe u

open PrimeSpectrum Algebra.TensorProduct
open scoped TensorProduct

variable {A k : Type u} [CommRing A] [Field k]

/- Lemma 68.15.1: Let `A` be a ring and `k` a field. Let `p n`, `n ≥ 1`, be a
sequence of pairwise distinct primes of `A`, and for each `n` let
`k →+* κ(p n)` be an embedding. Then the closure of the image of the coproduct
of `Spec(κ(p n) ⊗[k] κ(p m))` over `n ≠ m` in `Spec(A ⊗[ℤ] A)` meets the
diagonal `Spec(A) ⟶ Spec(A ⊗[ℤ] A)`. -/

