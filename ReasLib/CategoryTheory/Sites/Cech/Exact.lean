/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.CategoryTheory.Sites.Cech.Additive
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Presheaf.Cech.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of Cech complexes

Restriction to a slice is exact without additive hypotheses.  For an Abelian
coefficient category, the Cech-complex functor is left exact as soon as the
required products exist; exactness of those products is needed only for the
right exact and exact declarations.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe w vA uA v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Cech

variable {A : Type uA} [Category.{vA} A]
variable (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [HasProducts.{w} A]

section LeftExact

variable [Preadditive A] [HasFiniteLimits A]

end LeftExact

section Exact

variable [Abelian A] [AB4StarOfSize.{w} A]

end Exact

end Cech

namespace Cech.FixedTarget

open CategoryTheory.Limits

variable {U : C} {ι : Type w}
variable (family : ι → Over U)
variable [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

end Cech.FixedTarget

end CategoryTheory
