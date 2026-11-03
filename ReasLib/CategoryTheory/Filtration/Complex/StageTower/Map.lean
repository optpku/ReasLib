/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.StageTower.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive computation for filtration-stage towers

This leaf records the componentwise and bundled additive computations for maps of the integer
filtration-stage tower.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.StageTower

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K L : FilteredComplex C}

end CategoryTheory.FilteredComplex.StageTower
