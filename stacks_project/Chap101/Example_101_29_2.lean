/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine.Strata
import StacksCheckRecall

/-!
# Example 101.29.2

The weighted `𝔾ₘ`-action on infinite affine space over a field yields an algebraic stack
`[U / 𝔾ₘ]` with an infinite stratification by reduced locally closed gerbes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.AlgebraicStack.WeightedInfiniteAffine
open AlgebraicGeometry.Groupoids.Hom FiberedCategoryOver.Groupoids.Hom
open scoped AlgebraicGeometry Bicategory

universe u

/- Example 101.29.2 (1): for a field `k` and a prime `p`, the quotient
of the action `t · x_i = t^(p^i) x_i` on `Spec(k[x_i | i : ℕ])` is an algebraic stack. -/

/- Example 101.29.2 (2): the quotient strata are reduced locally closed substacks.
The finite locus has its first `i` coordinates zero and `x_i` invertible;
the infinite locus has every coordinate zero. -/

/- Example 101.29.2 (3): each finite stratum is a gerbe over a scheme with
stabilizer group scheme `μ_(p^i)`. -/

/- Example 101.29.2 (4): the infinite stratum is a gerbe over a scheme with
multiplicative stabilizer group scheme. -/

/- Example 101.29.2 (5): the quotient-stratum images partition the ambient points. -/

/- Example 101.29.2 (6): a reduced locally closed gerbe whose image is a nonempty
union of the specified strata contains exactly one of these strata. -/

