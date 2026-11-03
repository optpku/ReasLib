/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of Scalars for Left Differential Graded Modules

Restriction of scalars for left differential graded modules is obtained canonically by changing
handedness, restricting the resulting right module along the opposite DGA homomorphism, and
changing handedness back.  This avoids a second implementation of the action and its Koszul signs.

The file also names the derived category of left DG modules and the canonical functor into it.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory

namespace CochainDGAlgebra.Hom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R} {E : CochainDGAlgebra.{u, w} R}
  {F : CochainDGAlgebra.{u, x} R}

end CochainDGAlgebra.Hom

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]

namespace Derived

end Derived

end LeftDifferentialGradedModule
