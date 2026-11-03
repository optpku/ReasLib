/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual
public import ReasLib.CategoryTheory.Filtration.SequentialInverse.Closure

/-!
# Property I for differential graded modules

Property I is the intrinsic inverse filtration of a right module over a differential graded
algebra.  Its successive kernels are explicitly presented as products of shifts of `Aᵛ`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

namespace PropertyI

namespace Piece

end Piece

namespace Filtration

end Filtration

end PropertyI

namespace PropertyI.Filtration

end PropertyI.Filtration

namespace HasPropertyI

end HasPropertyI

end DifferentialGradedModule
