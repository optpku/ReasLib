/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Orthogonal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Milnor

/-!
# Property I modules are K-injective
-/

@[expose] public section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.HasPropertyI

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.HasPropertyI
