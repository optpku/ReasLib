/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Immersion
import StacksCheckRecall

/-!
# Base change of immersions of algebraic stacks

Immersions, closed immersions, and open immersions of algebraic stacks are
stable under arbitrary two-fibre-product base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- Lemma 100.9.2. Base change of an immersion of algebraic stacks is an
immersion; the same holds for closed and open immersions. -/

/- Lemma 100.9.2, closed immersion case. -/

/- Lemma 100.9.2, open immersion case. -/

end AlgebraicGeometry.Groupoids.Hom
