/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/- Lemma 59.79.2: for a closed immersion `i : Z ⟶ X` and an injective abelian sheaf `G` on
`Z.smallEtaleTopology`, the positive right-derived functors of the sheaf of sections with support
in `Z` vanish on the direct image `i_* G`. -/

