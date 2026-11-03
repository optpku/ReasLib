/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
import StacksCheckRecall

@[expose] public section

/-!
Lemma 17.28.9 (08TF): for a surjective morphism in a tower of commutative-ring sheaves, the
conormal sequence
`I / I ^ 2 ⟶ O₃ ⊗[O₂] Ω(O₂/O₁) ⟶ Ω(O₃/O₁) ⟶ 0`
is exact, and its left map sends a cotangent class represented by `x` to `1 ⊗ d x`.

The reusable owner is formulated on an arbitrary site.  Surjectivity is represented by
`Sheaf.IsLocallySurjective`, which specializes to surjectivity on stalks for sheaves on a
topological space.
-/

/- Lemma 17.28.9 (08TF) (1): exactness at the base-changed differentials. -/

/- Lemma 17.28.9 (08TF) (2): exactness at the final zero term. -/

/- Lemma 17.28.9 (08TF) (3): the left map is `x ↦ 1 ⊗ d x` on generators. -/

#check @KaehlerDifferential.kerCotangentToTensor_toCotangent
