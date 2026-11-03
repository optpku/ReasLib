/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Linear
public import ReasLib.CategoryTheory.Monoidal.Bimod.Tensor.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear balanced tensor functors of bimodules

In a monoidal `k`-linear category, balanced tensor product is `k`-linear in each variable
separately. The product-domain bifunctor is deliberately not declared jointly linear.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe w u v

namespace CategoryTheory.Bimod

variable {k : Type w} [Semiring k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C]
variable [MonoidalCategory C] [monoidalPreadditive : MonoidalPreadditive C]
variable [monoidalLinear : MonoidalLinear k C]
variable [hasCoequalizers : HasCoequalizers C]
variable [preservesTensorLeft :
  ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [preservesTensorRight :
  ∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {R S T : Mon C}

include monoidalPreadditive monoidalLinear hasCoequalizers preservesTensorLeft preservesTensorRight

variable (P : Bimod R S) (Q : Bimod S T)

end CategoryTheory.Bimod

end
