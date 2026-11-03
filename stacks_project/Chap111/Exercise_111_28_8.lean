/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.LocalRing.EmbeddingDimensionTwo

/-!
# Cohen–Macaulay rings of dimension one and embedding dimension two

The six clauses identify the regularity, maximal-ideal power, existence,
relation-ideal, and Hilbert-function statements for a cotangent linear form
relatively prime to the eventual homogeneous relation.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

/- Exercise 111.28.8 (1): a lift of a cotangent linear form relatively prime to `F`
is a nonzerodivisor. -/

/- Exercise 111.28.8 (2): the maximal-ideal power formula holds for all sufficiently
large exponents, with `d = F.totalDegree`. -/

/- Exercise 111.28.8 (3): an infinite residue field guarantees the existence of a
lift whose cotangent linear form is relatively prime to `F`. -/

/- Exercise 111.28.8 (4): for the selected lift, the maximal-ideal power formula
holds for every exponent at least `F.totalDegree`. -/

/- Exercise 111.28.8 (5): the associated-graded presentation relation ideal is `(F)`. -/

/- Exercise 111.28.8 (6): the positive-degree Hilbert function takes the values
`2, 3, …, d - 1, d, d, …`, namely `min (n + 1) F.totalDegree`. -/

