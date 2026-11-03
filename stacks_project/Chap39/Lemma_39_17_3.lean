/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap39.Definition_39_17_2_Stabilizer
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.Action
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Groupoid

export AlgebraicGeometry.GroupoidScheme
  (arrowsOverTarget
    arrowsOverTarget_hom

    )

/- Lemma 39.17.3: the stabilizer group scheme of a groupoid scheme acts canonically on
the arrow scheme over the target, with action induced by groupoid composition. -/

end AlgebraicGeometry.Scheme.Groupoid
