/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Vanishing
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.13.8

Filtered truncations and their universal properties are owned by the neutral
`FilteredComplex.Replace` API.  The chapter entry only recalls the three source-facing
consequences of associated-graded cohomology vanishing.
-/

/- Lemma 13.13.8 (1): lower associated-graded cohomology vanishing gives a finite filtered
replacement whose underlying complex is strictly bounded below. -/

/- Lemma 13.13.8 (2): upper associated-graded cohomology vanishing gives a finite filtered
replacement whose underlying complex is strictly bounded above. -/

/- Lemma 13.13.8 (3): eventual associated-graded cohomology vanishing gives a bounded
comparison square of finite filtered replacements. -/

/- The explicit bounded replacement owner exposes the three representatives, four maps,
commutative square, quasi-isomorphisms, and strict bounds through named projections. -/

/- Compatibility bridge to the source-facing nested existential. -/

