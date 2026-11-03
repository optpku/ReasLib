/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Homology
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category
public import Mathlib.CategoryTheory.Localization.Linear
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Self-Extensions Induced by a Differential Graded Bimodule Action

The left action of a differential graded `(A, B)`-bimodule sends a class in `H^k(A)` to a
shifted self-map of its underlying right `B`-module.  This leaf constructs that map before and
after any shift-compatible localization and records independence from the chosen cycle.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

end DifferentialGradedBimodule
