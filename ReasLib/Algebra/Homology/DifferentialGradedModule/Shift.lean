/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifts of Differential Graded Modules

This leaf owns the canonical integer shift for right differential graded
modules, its action on morphisms, and the corresponding computation API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

open scoped DifferentialGradedModule

end DifferentialGradedModule
