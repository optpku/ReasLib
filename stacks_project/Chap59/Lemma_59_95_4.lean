/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension.FieldExtension
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 59.95.4: if `L / K` is a field extension, then
`cohomologicalDimension (Spec (CommRingCat.of L)) ≤
  cohomologicalDimension (Spec (CommRingCat.of K)) +
    Cardinal.toENat (Algebra.trdeg K L)`. Infinite transcendence degree is read as `⊤`. -/

/- Vanishing bound form of the field-extension comparison for cohomological dimension. -/

end
