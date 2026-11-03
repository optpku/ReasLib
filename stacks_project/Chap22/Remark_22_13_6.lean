/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Evaluation
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace DifferentialGradedModule.InternalHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

variable (N : CochainComplex (ModuleCat.{v} R) ℤ)

/- Remark 22.13.6 (0FQ8): Koszul-signed evaluation transposes to the canonical right-DG-module
map from `M` into its double internal Hom. -/

end DifferentialGradedModule.InternalHom
