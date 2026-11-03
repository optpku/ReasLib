/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.NoetherianRestriction
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory Limits

namespace CategoryTheory.DerivedCategory.LocalCohomology

/- Lemma 51.2.6 (1): vanishing in degree `i` at every prime in `V(I) ∖ V(I')`
implies surjectivity of support restriction in degree `i ≥ 0`. -/

/- Lemma 51.2.6 (2): vanishing in degree `i - 1` at every prime in `V(I) ∖ V(I')`
implies injectivity of support restriction in degree `i ≥ 0`. -/

/- Lemma 51.2.6 (3): vanishing in degrees `i` and `i - 1` at every prime in
`V(I) ∖ V(I')` implies bijectivity of support restriction in degree `i ≥ 0`. -/

end CategoryTheory.DerivedCategory.LocalCohomology
