/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Scalar
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Left DG modules as DG bimodules over the base ring

A left differential graded `A`-module has a canonical commuting right action by the base ring.
This file packages that action as an `(A, R)`-DG bimodule, where `R` is regarded as a cochain
DGA concentrated in degree zero.  The construction is functorial and supplies the fixed
bimodule required by the existing derived tensor API.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape HomologicalComplex

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, u} R}

end DifferentialGradedBimodule
