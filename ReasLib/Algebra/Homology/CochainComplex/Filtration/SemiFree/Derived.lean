/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.SemiFree.Finite
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite Cell Retracts in Derived Categories

This leaf packages the derived-category property of being a retract of the
image of a cochain complex with a finite cell filtration.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape DerivedCategory

noncomputable section

universe u

namespace CochainComplex

variable {A : Type u} [Ring A]

/-- A derived object is a finite cell retract when it is a retract of the image of a cochain
complex that admits a finite cell filtration. -/
@[stacks 09R3 "finite cell retracts"]
def IsFiniteCellRetract (E : DerivedCategory (ModuleCat A)) : Prop :=
  ∃ P : ModuleCat.DGMod A, SemiFreeFiltration.HasFiniteCellFiltration P ∧
    Nonempty (Retract E (DerivedCategory.Q.obj P))

end CochainComplex
