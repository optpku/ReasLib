/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Commutation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

/- Lemma 42.46.6 (1): for a perfect derived module whose Chern classes are defined, the
canonical derived Chern class `c_p(E)` is in the center of `A^*(X)`. -/

/- Lemma 42.46.6 (2): if `g : X' → X` is locally of finite type and `c ∈ A^*(X' → X)`, then
`c ∘ c_p(E) = c_p(Lg^*E) ∘ c`. -/

end AlgebraicGeometry.ChernClass
