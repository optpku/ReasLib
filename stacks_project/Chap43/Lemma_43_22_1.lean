/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {k : Type u} [Field k]
  (X Y : SchemeOverField k) [Variety X] [Variety Y]
  [Scheme.Regular X.left] [Scheme.Regular Y.left]
  (f : X ⟶ Y) [Flat f.left] [IsProper f.left]
  (r s : ℤ)

/- Lemma 43.22.1 (1): for a flat proper morphism of nonsingular varieties, proper
intersection with the flat pullback of `beta` at the canonical relative-dimension gap
implies proper intersection after pushforward. -/

/- Lemma 43.22.1 (2): under the same hypotheses, proper pushforward satisfies
the projection formula for intersection against `beta`. -/

end AlgebraicGeometry.AlgebraicCycle
