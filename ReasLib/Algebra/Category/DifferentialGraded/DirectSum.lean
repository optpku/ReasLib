/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Closed

/-!
# Binary direct sums in differential graded categories

Closed degree-zero morphisms already form the ordinary preadditive category `Comp R A`.
Consequently a concrete direct sum in that category is exactly mathlib's
`BinaryBiproductData`; no additional differential-graded choice or typeclass is needed.
-/

@[expose] public section

namespace DifferentialGradedCategory

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory R A]

end DifferentialGradedCategory
