/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.CategoryTheory.Filtration.Sequential.Successive

/-!
# Property P for differential graded modules

Property P is the intrinsic cellular filtration of a right module over a differential graded
algebra.  Its cells are coproducts of shifts of the regular module.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace PropertyP

namespace Piece

end Piece

end PropertyP

namespace PropertyP.Filtration

end PropertyP.Filtration

namespace HasPropertyP

end HasPropertyP

end DifferentialGradedModule
