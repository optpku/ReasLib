/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteProduct.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
import StacksCheckRecall

/-!
# Dimension of an algebraic space versus its underlying topological space

Étale-local dimension need not agree with the local topological Krull dimension of
the space of points. The two standard counterexamples are `𝔸¹_k / ℤ` and the infinite
product algebraic space of Example 65.14.9; they do agree on decent algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient

/- Remark 107.5.1 (1): if `k` is a field of characteristic zero and `X = space k` is the
algebraic space `𝔸¹_k / ℤ`, then `dimensionAt x = 1` at every point `x` of `X`. -/

/- Remark 107.5.1 (2): the underlying topological space `Points (space k)` of `𝔸¹_k / ℤ`
carries the indiscrete topology. -/

/- Remark 107.5.1 (3): the underlying topological space `Points (space k)` of `𝔸¹_k / ℤ`
has topological Krull dimension `0`. -/

/- Remark 107.5.1 (4): at every point `x` of `Points (space k)`, the local topological
Krull dimension is `0`. -/

end AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

/- Remark 107.5.1 (5): in Algebraic Spaces, Example 65.14.9, the étale cover `U = cover k`
has local topological Krull dimension `0` at every point, so the algebraic space is of
dimension `0` at each of its points. -/

/- Remark 107.5.1 (5): the algebraic space of the infinite-product quotient has
étale-local dimension zero at every point. -/

/- Remark 107.5.1 (6): the presentation-level space of points `spacePoints k` is of
topological Krull dimension `1`. -/

/- Remark 107.5.1 (7): off the generic point, the local topological Krull dimension of
`spacePoints k` is `1`. -/

/- Remark 107.5.1 (7), corrected generic-point case: the local topological Krull
dimension at the generic point is zero. -/

/- Remark 107.5.1 (8): `|X|` is irreducible. -/

/- Remark 107.5.1 (9): `|X|` admits a generic point. -/

end AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 107.5.1 (10): on a decent algebraic space, étale-local dimension agrees with
the local topological Krull dimension of `|X|`. -/

/- Remark 107.5.1 (11): a quasi-separated algebraic space is decent. -/

end AlgebraicGeometry.AlgebraicSpace
