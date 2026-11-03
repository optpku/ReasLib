/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Diagonal.Intersection
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : SchemeOverField k)
  [LocallyOfFiniteType X.hom]
  (r s : ℤ)

section

variable [Variety X] [Scheme.Regular X.left]

/- Lemma 43.19.2 (1): the exterior product of two properly intersecting cycles intersects the
diagonal cycle properly. -/

/- Lemma 43.19.2 (2): diagonal pushforward of the intersection equals the intersection of the
diagonal cycle with the exterior product. -/

end

section

variable [ProperVariety X] [Scheme.Regular X.left]

/- Lemma 43.19.2 (3): for a proper variety, first-projection pushforward of the diagonal
intersection recovers the original intersection cycle. -/

end

end AlgebraicGeometry.AlgebraicCycle
