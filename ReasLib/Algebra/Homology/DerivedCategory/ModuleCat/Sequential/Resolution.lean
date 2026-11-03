/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sequential.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sequential.HomologicalComplex
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representatives over sequential varying-ring systems

@stack 091F
@stack 091G

This file owns cochain representatives of derived objects in a sequential varying-ring module
category with controlled transition maps or controlled stagewise K-flatness.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u

namespace CategoryTheory.SequentialInverseSystem.ModuleSystem

-- Local instance justification (instance diamond): these existence statements use the standard
-- derived category of the Grothendieck-abelian varying-ring module category; no model is exported.
attribute [local instance] HasDerivedCategory.standard

end CategoryTheory.SequentialInverseSystem.ModuleSystem
