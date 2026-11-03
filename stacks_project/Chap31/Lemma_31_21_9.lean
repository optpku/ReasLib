/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Neighborhood

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- Both morphisms in a composable pair are regular immersions near a specified source point
and its image. -/
abbrev regularImmersionNearFactors {X Y Z : Scheme.{u}}
    (i : Z ⟶ Y) (j : Y ⟶ X) (z : Z) : Prop :=
  IsRegularImmersionNear i z ∧ IsRegularImmersionNear j (i.base z)

end AlgebraicGeometry

/- Lemma 31.21.9: let `i : Z ⟶ Y` and `j : Y ⟶ X` be immersions of schemes, let `z : Z`,
and let the corresponding points of `Y` and `X` be their images. If `X` is locally Noetherian,
then the following are equivalent: both factors are regular immersions near the relevant points;
the first factor and the composite are regular immersions near `z`; and the composite is a
regular immersion near `z` while the canonical conormal transitivity complex is split exact on
a neighborhood of `z`. -/

