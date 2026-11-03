/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Preadditive
public import ReasLib.CategoryTheory.Monoidal.Bimod.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive balanced tensor functors of bimodules

Balanced tensor product is additive in each variable separately. This leaf records the
fixed-variable functors and their map formulas at the generic bimodule level.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [MonoidalCategory C] [monoidalPreadditive : MonoidalPreadditive C]
variable [hasCoequalizers : HasCoequalizers C]
variable [preservesTensorLeft :
  ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [preservesTensorRight :
  ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {R S T : Mon C}

include monoidalPreadditive hasCoequalizers preservesTensorLeft preservesTensorRight

variable (P : Bimod R S) (Q : Bimod S T)

end CategoryTheory.Bimod

end
