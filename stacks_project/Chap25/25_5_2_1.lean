/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Cohomology
import StacksCheckRecall

/- Equation 25.5.2.1: the product-of-sections complex of a semi-representable hypercovering is
canonically identified with the Hom complex out of its degreewise free abelian sheafification. -/

#check @CategoryTheory.HypercoveringOf.Cech.sectionsFunctor

