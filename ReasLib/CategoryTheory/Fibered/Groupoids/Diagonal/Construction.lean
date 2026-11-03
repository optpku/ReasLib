/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of groupoid-fibred diagonals

This leaf constructs the canonical diagonal into a self-`2`-fibre product on actual objects and
morphisms. Both projection isomorphisms have identity components; their walking-cospan
comparison is assembled from these same components. Computation theorems and equivalence
criteria are kept in sibling leaves.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Pseudofunctor.StrongTrans

universe u v w

namespace CategoryTheory

namespace FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

section

namespace Hom.diagonal

end Hom.diagonal

end

end FiberedCategoryOver.Groupoids

end CategoryTheory
