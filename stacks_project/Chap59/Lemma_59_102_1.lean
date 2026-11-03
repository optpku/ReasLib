/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Ph
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.102.1: The small-to-big inverse image of a small étale sheaf
satisfies ph descent; it is already a bundled big étale sheaf. -/

/- Lemma 59.102.1 (sections): The specified comparison identifies
Γ(X, f_small⁻¹ F) with the sections of π_S⁻¹ F over X. -/

/- Lemma 59.102.1 (ph identification): The canonical comparison unit
identifies π_S⁻¹ F with the restriction of ε_S⁻¹ π_S⁻¹ F. -/

end AlgebraicGeometry.Scheme
