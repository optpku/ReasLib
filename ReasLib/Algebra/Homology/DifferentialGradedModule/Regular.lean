/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Regular Differential Graded Module

A cochain differential graded algebra is canonically a right module over itself.  Its integer
shifts are the free rank-one differential graded modules.  This leaf exposes their universal
mapping properties in the closed and homotopy categories.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace RegularModule

end RegularModule

end CochainDGAlgebra
