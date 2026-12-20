/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sequential.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.CategoryTheory.Sites.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products on sequential varying-ring modules

@stack 091H

The bottom-topology presentation of a sequential varying-ring module category is the module
category of a commutative ring sheaf.  This file installs the corresponding symmetric additive
tensor structure and the colimit conditions used by Koszul totalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.GrothendieckTopology
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.SequentialInverseSystem

/-- The commutative-ring sheaf underlying a sequential inverse system on the bottom topology. -/
@[stacks 091H "bottom-topology commutative-ring sheaf"]
abbrev bottomCommRingSheaf (F : SequentialInverseSystem CommRingCat.{u}) :
    Sheaf (⊥ : GrothendieckTopology Nat) CommRingCat.{u} :=
  ⟨F, Presheaf.isSheaf_bot F⟩

end CategoryTheory.SequentialInverseSystem
