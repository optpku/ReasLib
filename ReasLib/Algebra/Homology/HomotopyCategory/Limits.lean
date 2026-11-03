/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Products and Coproducts in Homotopy Categories

Products and coproducts of homological complexes descend through the quotient by homotopy.
This is specific to discrete diagram shapes: it does not assert that a homotopy category has
general limits or colimits.
-/

open CategoryTheory
open CategoryTheory.Limits

universe v u w t

namespace HomotopyCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} (c : ComplexShape ι) (J : Type t)

end HomotopyCategory
