/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Smooth
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicSpace GroupoidsOver
open FiberedCategoryOver Opposite TopologicalSpace
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 98.27.15. An adic morphism from a scheme completion that is versal
at a closed point is smooth after restricting to one open neighbourhood. -/

