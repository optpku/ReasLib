/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap60.Remark_60_24_9_Base_change_isomorphism_BaseSections
public import stacks_project.Chap60.Remark_60_24_11_Comparison_ModuleDerivedSections
public import stacks_project.Chap60.Definition_60_11_3_Crystal
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Tactic.CrossRefAttribute

public import ReasLib.AlgebraicGeometry.Crystalline.Cohomology.Perfect
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients SheafOfModules

universe u

/- Remark 60.24.12 (Perfectness): crystalline cohomology of a finite locally free
quasi-coherent crystal on a proper smooth scheme over the closed fibre of a
divided-power ring with nilpotent `p` is perfect over the base ring. -/

