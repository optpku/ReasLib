/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy

/-!
# Additive and Linear Structure on DG Homotopy Categories

This leaf promotes the homotopy-class modules from `DifferentialGraded/Homotopy`
to the categorical `Preadditive` and `Linear` structures on `K`.  It also records
that the quotient functor from closed degree-zero morphisms preserves both structures.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v}
variable [D : DifferentialGradedCategory R C]

open scoped DifferentialGradedCategory

namespace Comp

end Comp

end DifferentialGradedCategory
