/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion.Composition
import StacksCheckRecall

/-!
# Composition of immersions of algebraic stacks

A composition of immersions, closed immersions, or open immersions of algebraic
stacks is again an immersion, closed immersion, or open immersion respectively.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/- Lemma 100.9.3 (1): compositions of immersions of algebraic stacks are
immersions. -/

/- Lemma 100.9.3 (2): compositions of closed immersions of algebraic stacks are
closed immersions. -/

/- Lemma 100.9.3 (3): compositions of open immersions of algebraic stacks are
open immersions. -/

end AlgebraicGeometry.Groupoids.Hom
