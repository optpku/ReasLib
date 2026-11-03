/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.Derived.Bounded.Relations
import StacksCheckRecall

@[expose] public section

/- Definition 13.13.7 (`05S4`): bounded finite-filtered derived categories are full subcategories
cut out by the standard t-structure after derived associated graded. -/

/- Membership, the two-sided intersection, and canonical inclusions are the reusable API around
the three category owners. -/

