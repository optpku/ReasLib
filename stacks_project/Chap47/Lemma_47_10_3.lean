/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.RegularBaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DerivedCategory.CechCompletion
open CategoryTheory.DerivedCategory.LocalCohomology.BaseChange

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

/- Lemma 47.10.3 (1): after derived extension of scalars along `f`, the canonical
comparison from `RΓ_I(A)` to `RΓ_Z(A)` is an isomorphism in `D(B)`. -/

/- Lemma 47.10.3 (2): the canonical base-change comparison identifies
`RΓ_Z(A) ⊗_A^L B` with `RΓ_Y(B)` in `D(B)`, where `Y = V(I.map f)`. -/

/- Lemma 47.10.3 (3): for the target-ring object presented as the derived scalar
extension of the regular `A`-module, the canonical comparison identifies
`RΓ_{I.map f}(B)` with `RΓ_Y(B)` in `D(B)`. -/

end CategoryTheory.DerivedCategory.LocalCohomology
