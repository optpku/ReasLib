/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Counterexample
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 59.90.3: with `f : X ⟶ S` and `n` as in Remark 59.88.1, assume `n` is
invertible on `S` and that `BC(f, n, q - 1)` holds but `BC(f, n, q)` fails for
some `q ≥ 1`. Then there is a pair of cartesian squares `X ← X' ← Y` over
`S ← S' ← Spec(K)` with `S'` affine integral normal, `K` the algebraically
closed function field of `S'`, and some `d ∣ n` such that `R^q h_*(ℤ/dℤ)` is
nonzero. -/

end
