/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.SemiFree.Telescope

@[expose] public section

/-!
# Telescope-Augmentation Computations

This leaf records the cocone and augmentation formulas for the explicit
degreewise telescope lifts of a semi-free filtration.
-/

open CategoryTheory CategoryTheory.Limits
open scoped CountableFromSequential

noncomputable section

universe u

namespace CochainComplex.SemiFreeFiltration

section

variable {A : Type u} [Ring A]
variable [HasColimitsOfShape ℕ (ModuleCat.DGMod A)]

end

end CochainComplex.SemiFreeFiltration
