/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty.AffineCriterion
import StacksCheckRecall

open CategoryTheory

universe u

open AlgebraicGeometry

/- Lemma 35.36.2: A scheme morphism property stable under base change and finite
coproducts satisfies descent for a non-Zariski topology if descent data for affine
singleton covers are effective. -/

