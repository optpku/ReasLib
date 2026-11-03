/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.SectionComponent.Shrinking

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 37.29.3: for a finite-type morphism with a section and a point `y`,
there is a nonempty open of the reduced closure of `y` whose base change makes
the inverse image of the section-selected component locus open and closed. -/

