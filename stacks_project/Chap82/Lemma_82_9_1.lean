/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.DimensionFormula

/-!
# δ-dimension of inverse images under flat morphisms

The corrected closed-preimage formula, its upper bound and surjective case, and
the component domination and dimension statements for good algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

/- Lemma 82.9.1 (1), with the authorized correction: the dimension of a nonempty
closed inverse image equals that of the closure of the intersection of the closed
subset with the morphism's range, plus `r`; the whole-target equality need not hold. -/

/- Lemma 82.9.1: the upper-bound consequence of the corrected formula. -/

/- Lemma 82.9.1: equality with the entire closed subset under surjectivity. -/

/- Lemma 82.9.1 (2): every inverse-image component dominates the irreducible closed subset. -/

/- Lemma 82.9.1 (3): every inverse-image component has `δ`-dimension shifted by `r`. -/

/- Lemma 82.9.1: an integral closed component admits a dominant morphism over `f`. -/

/- Lemma 82.9.1: the dimension shift for integral closed subspaces. -/

end AlgebraicGeometry.AlgebraicSpace.Hom
