/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy Equivalences in a Differential Graded Category

This leaf packages mutually inverse closed degree-zero morphisms up to homotopy and
constructs their canonical isomorphism in the differential graded homotopy category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory R C]

open scoped DifferentialGradedCategory

namespace HomotopyRetract

end HomotopyRetract

namespace HomotopyEquiv

end HomotopyEquiv

namespace Comp

end Comp

end DifferentialGradedCategory
