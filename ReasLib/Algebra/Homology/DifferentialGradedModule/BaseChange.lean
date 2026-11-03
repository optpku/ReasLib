/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Ulift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.ChangeOfRings
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Ulift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base Change of Differential Graded Modules

For an `R`-algebra `S`, this file constructs the ordinary base change `M ⊗[R] S` of a
right differential graded `A`-module as a right module over `A ⊗[R] S`.  The action is the
Koszul action on the total tensor complex.  It also owns the canonical comparison with relative
tensor extension along `A ⟶ A ⊗[R] S`.  The primary construction uses the common carrier
`max uA uS`; an explicit `DifferentialGradedModule.ulift` transport is a separate bridge and
can be used only when its resulting carrier matches this boundary.
-/

@[expose] public section

noncomputable section

universe uR uS uA

open CategoryTheory
open ComplexShape DifferentialGradedCategory HomologicalComplex
open scoped DifferentialGradedCategory TensorProduct

namespace DifferentialGradedModule.BaseChange

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
variable {A : CochainDGAlgebra.{uR, uA} R}

end DifferentialGradedModule.BaseChange
