/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Distance.AffineSpace
import StacksCheckRecall

@[expose] public section

open Set TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/- Example 52.18.4 (1): in affine `n`-space over a field, the distance from `y` to
a closed point `z` to which `y` specializes is the dimension of `closure {y}`. -/

/- Example 52.18.4 (2): in affine `n`-space over a field, the distance from `y` to
a closed point `z` to which `y` does not specialize is one more than the dimension of
`closure {y}`. -/

/- Example 52.18.4 (3): if the closure of `y` is contained in the closed subvariety
`Z` of affine space, then the distance from `y` to `Z` is zero. -/

/- Example 52.18.4 (4): if a closed subvariety `Z` of affine space is contained in
`closure {y}`, then the distance is `dim (closure {y}) - dim Z`. -/

/- Example 52.18.4 (5): if `dim (closure {y}) ≤ dim Z` but `closure {y}` is not
contained in the closed subvariety `Z`, then the distance from `y` to `Z` is one. -/

/- Example 52.18.4 (6): if `dim Z < dim (closure {y})` but `Z` is not contained
in `closure {y}`, then the distance is `dim (closure {y}) - dim Z + 1`. -/

/- Example 52.18.4 (7): for a finite-type scheme over a field, the distance from
`y` to a closed point `z` is `dim (closure {y}) + t`, where `t` is the minimum length
of a chain of one-dimensional point closures connecting `z` to a closed point of
`closure {y}`. -/

end AlgebraicGeometry.Scheme
