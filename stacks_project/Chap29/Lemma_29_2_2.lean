/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Factorization
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Z Z' : Scheme.{u}} (i : Z ⟶ X) (i' : Z' ⟶ X)
  [IsClosedImmersion i] [IsClosedImmersion i']
variable (a : Z ⟶ Z')

/- Lemma 29.2.2 (1): a closed immersion factors through another closed immersion exactly when
the latter's kernel ideal sheaf is contained in the former's kernel ideal sheaf. -/

/- Lemma 29.2.2 (2): a factor map between closed immersions is a closed immersion. -/

/- Lemma 29.2.2 (3): two closed immersions are isomorphic over their target exactly when their
kernel ideal sheaves are equal. -/

end AlgebraicGeometry
