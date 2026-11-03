/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DegreeZero
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Triangulated Degree-Zero Comparisons

The concrete passage from complexes of ordinary modules to modules over a degree-zero DGA
commutes with shifts degreewise.  This file descends that comparison first to homotopy
categories and then through the derived localization.
-/

@[expose] public section

noncomputable section

universe uR uA w

open CategoryTheory ComplexShape DifferentialGradedCategory
open scoped ModuleCat.Algebra

namespace DifferentialGradedModule.DegreeZero

variable (R : Type uR) [CommRing R]
variable (A : Type uA) [Ring A] [Algebra R A]

end DifferentialGradedModule.DegreeZero
