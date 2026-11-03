/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Flasque

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.tilde

/- Lemma 110.47.1 (1): there exists an affine scheme `X = Spec A` and an injective
`A`-module `J` such that `tilde J` is not a flasque sheaf on `X`. -/

/- Lemma 110.47.1 (2): there exist an affine scheme `X = Spec A`, an injective
`A`-module `J`, and a standard open `U = PrimeSpectrum.basicOpen f` such that the
restriction `Γ(X, tilde J) ⟶ Γ(U, tilde J)` is not surjective. -/

end AlgebraicGeometry.tilde
