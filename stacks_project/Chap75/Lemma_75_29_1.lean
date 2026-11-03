/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Truncation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory CategoryTheory.Limits
open DerivedCategory.TStructure
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Lemma 75.29.1: on a quasi-compact quasi-separated algebraic space `X` over a scheme `S`,
for `P` perfect in `D(𝒪_X)`, `E` in `D_QCoh(𝒪_X)`, and `a : ℤ`, eventual vanishing of
`Hom(P⟦-i⟧, E)` in `D(𝒪_X)` for `i ≫ 0` is equivalent to the same vanishing after replacing
`E` by `(t.truncGE a).obj E`. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
