/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Exact
import StacksCheckRecall

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/- Lemma 36.16.2: for every `a : ℤ`, standard projective `n`-space over `A` admits
an exact cochain complex of vector bundles, supported in degrees `0` through `n + 1`,
whose degree-`i` term is the coproduct of `Nat.choose (n + 1) i` copies of
`twistingSheaf A n (a + i)`. -/

end AlgebraicGeometry.ProjectiveSpace
