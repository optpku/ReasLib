/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineChain

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineChain

variable (k : Type u) [Field k] {X : Scheme.{u}}
variable (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
variable (components : ℕ → (ProjectiveLine.scheme k ⟶ X))
variable [∀ j, IsClosedImmersion (components j)]

/- Example 42.19.5 (1): for a locally finite covering chain of projective lines whose infinity
point on each component is identified with the zero point on the next, the origin cycle on the
first component is rationally equivalent to zero. -/

/- Example 42.19.5 (2): for the same chain, every degree-zero Chow class is zero. -/

end AlgebraicGeometry.ProjectiveLineChain
