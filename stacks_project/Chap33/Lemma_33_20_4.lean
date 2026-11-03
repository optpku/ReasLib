/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FiberDimension

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

section

variable {k : Type u} [Field k]
variable {X Y : AlgebraicGeometry.SchemeOverField k} (f : X ⟶ Y)
variable [AlgebraicGeometry.LocallyAlgebraic X] [AlgebraicGeometry.LocallyAlgebraic Y]

/- Lemma 33.20.4 (1): for every `y : Y`, the fibre `X_y` is locally algebraic over the
residue field `κ(y)`. -/

variable [IrreducibleSpace X.left]

/- Lemma 33.20.4 (2a): if `X` is irreducible and `d = dim(X) - dim(Z)` for the reduced closure
`Z` of `f(X)`, then every local fibre dimension is at least `d`. -/

/- Lemma 33.20.4 (2b): if `X` is irreducible, the locus where the local fibre dimension equals
`dim(X) - dim(Z)` is open. -/

/- Lemma 33.20.4 (2c): if `X` is irreducible, the locus where the local fibre dimension equals
`dim(X) - dim(Z)` is dense. -/

/- Lemma 33.20.4 (2d): if `X` is irreducible and the local ring of `Z` at the point above
`f(x)` has dimension at least one, then the local fibre dimension is at most
`dim(X) - dim(Z) + dim(𝒪_{Z, f(x)}) - 1`. -/

/- Lemma 33.20.4 (2e): if `X` is irreducible and the local ring of `Z` at the point above
`f(x)` has dimension one, then the local fibre dimension equals `dim(X) - dim(Z)`. -/

end

section

variable {k : Type u} [Field k]
variable {X Y : AlgebraicGeometry.SchemeOverField k} (f : X ⟶ Y)
variable [AlgebraicGeometry.LocallyAlgebraic X] [AlgebraicGeometry.LocallyAlgebraic Y]

/- Lemma 33.20.4 (3): for any `x : X` with `y = f(x)`, the local dimension of `X` at `x`
minus the local dimension of `Y` at `y` is at most the local dimension of `X_y` at `x`. -/

end
