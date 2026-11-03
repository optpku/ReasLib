/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ClosedImmersion
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

/- Lemma 59.46.3 (1): for a closed immersion `i : Z ⟶ X`, the stalk of the
small-étale pushforward of `G` at a geometric point outside `Set.range i.base`
is equivalent to the singleton type `PUnit`. -/

/- Lemma 59.46.3 (2): for a closed immersion `i : Z ⟶ X`, a chosen lift
`s : Spec (.of xbar.K) ⟶ Z` identifies the pushed-forward stalk at `xbar`
with the stalk of `G` at the induced geometric point of `Z`. -/

