/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat differential graded modules

K-flatness of a differential graded module is a property of its underlying complex over the
ground ring.  This file owns that bridge independently of property P or base change.
@stack 06XZ
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

end DifferentialGradedModule
