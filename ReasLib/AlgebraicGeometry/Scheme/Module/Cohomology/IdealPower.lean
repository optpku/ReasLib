/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Graded
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Product
public import ReasLib.RingTheory.ReesAlgebra.Grading.Decomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of products by ideal powers

This module constructs the degreewise cohomology of ideal-power products, the canonical
homogeneous Rees action, and the induced module structure.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry DirectSum SheafOfModules.RingedSite.GradedModuleSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace IdealPowerCohomology

end IdealPowerCohomology

end AlgebraicGeometry.Scheme.Modules
