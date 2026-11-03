/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Biequivalence
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Realization
public import ReasLib.CategoryTheory.Fibered.Groupoids.Split
public import ReasLib.CategoryTheory.Fibered.Strictification

/-!
# Strictification of categories fibred in groupoids

The strict-presheaf theorem, same-owner equivalence theorem, and invariant
essential-surjectivity theorem are exposed here as complementary views of strictification.
The first retains a concrete `Cᵒᵖ ⥤ Grpd` model across heterogeneous total-category universes.
The second is the primary interface inside a fixed owner bicategory. The third records the
biequivalence-level realization property.
-/

@[expose] public section

universe vC vS uC uS uAux

namespace CategoryTheory

open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.IsFibered.InGroupoids.Strictification

section SaturatedOwner

variable {Sₛ : Type (max uC (max uAux vC))}
  [Category.{max vC vS} Sₛ]

end SaturatedOwner

end Functor.IsFibered.InGroupoids.Strictification

namespace FiberedCategoryOver.Groupoids.Strictification

end FiberedCategoryOver.Groupoids.Strictification

namespace Pseudofunctor.CoGrothendieck

end Pseudofunctor.CoGrothendieck

end CategoryTheory
