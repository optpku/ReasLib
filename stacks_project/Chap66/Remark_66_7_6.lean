/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GermProperty.LocalRing.Examples
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocalRingProperty
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

/- Remark 66.7.6. If `P` is a property of local rings invariant under étale ring maps at corresponding
primes, then `𝒫(U, u) := P(𝒪_{U, u})` is an étale-local property of scheme germs. In
this situation, “the local ring of `X` at `x` has `P`” means `X` has this germ property
at `x`. -/

/- Remark 66.7.6 (1): Noetherianity of local rings is étale-local at corresponding primes. -/

/- Remark 66.7.6 (2): having Krull dimension `d` is étale-local at corresponding primes. -/

/- Remark 66.7.6 (3): regularity of local rings is étale-local at corresponding primes. -/

/- Remark 66.7.6 (4): being a discrete valuation ring is étale-local at corresponding
primes. -/

/- Remark 66.7.6 (5): reducedness of local rings is étale-local at corresponding primes. -/

/- Remark 66.7.6 (6): normality of local rings is étale-local at corresponding primes. -/

/- Remark 66.7.6 (7): being Noetherian of depth `k` is étale-local at corresponding primes. -/

/- Remark 66.7.6 (8): being Noetherian and Cohen–Macaulay is étale-local at corresponding
primes. -/

/- Remark 66.7.6 (9): being Noetherian and Gorenstein is étale-local at corresponding
primes. -/

