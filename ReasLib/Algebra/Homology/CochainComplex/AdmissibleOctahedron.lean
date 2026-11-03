/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Admissible
public import ReasLib.Algebra.Homology.HomotopyCategory.DegreewiseSplit.Octahedron
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Octahedra from admissible cochain maps

This leaf connects admissibility for the graded-forgetful functor to the reusable
degreewise-split quotient-row construction in the homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated ComplexShape
open HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

end CochainComplex
