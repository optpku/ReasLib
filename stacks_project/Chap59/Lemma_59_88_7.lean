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

universe u

/- Lemma 59.88.7: with `f : X ⟶ S` and `n` as in Remark 59.88.1, if
`BC(f, n, q - 1)` holds but `BC(f, n, q)` fails for some `q ≥ 1`, then there is a
pair of cartesian squares `X ← X' ← Y` over `S ← S' ← Spec(K)` with `S'` affine
integral normal, function field of `S'` algebraically closed, `K` algebraically
closed, `Spec(K) ⟶ S'` dominant, and some `d ∣ n` such that
`R^q h_*(ℤ/dℤ)` is nonzero. -/

end
