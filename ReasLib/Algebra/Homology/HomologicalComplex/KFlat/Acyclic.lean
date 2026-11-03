/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cycles of acyclic K-flat complexes

In an abelian monoidal category whose tensor product is right exact, the cycles of an acyclic,
termwise-flat K-flat cochain complex are flat.  This is the category-level owner; module-sheaf
files only provide source-facing specializations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace HomologicalComplex.IsKFlat

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ X : C, PreservesFiniteColimits (tensorRight X)]

end HomologicalComplex.IsKFlat
