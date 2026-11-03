/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Lefschetz
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/- Proposition 58.27.3: if `X` is proper over a field `k`, `L` is an ample invertible
`𝒪_X`-module, `s` is a global section of `L`, `Y = Z(s)`,
`depth(𝒪_{X,x}) + dim(closure {x}) > 2` for every `x` in `X \ Y`, and purity holds for
`𝒪_{X,x}` at every closed point of `X \ Y`, then restriction `FÉt_X → FÉt_Y` is an
equivalence. -/

/- The connectedness consequence of Proposition 58.27.3. -/

/- The induced map on étale fundamental groups is an isomorphism. -/

end AlgebraicGeometry.Scheme
