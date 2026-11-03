/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Shift
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DifferentialGradedModule

noncomputable section

universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

variable  (k : ℤ)

/- Remark 22.30.2 (0FQR): the sign-free comparison identifies the shift of fixed-source
internal Hom with internal Hom into `P[k]`. -/

