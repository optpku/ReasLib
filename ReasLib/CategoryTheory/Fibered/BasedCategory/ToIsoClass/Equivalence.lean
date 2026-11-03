/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.ToIsoClass
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic

/-!
# Equivalence of the canonical morphism to fibrewise isomorphism classes
-/

@[expose] public section

universe uC vC uG vG

namespace CategoryTheory.BasedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {G : Type uG} [Category.{vG} G]

end CategoryTheory.BasedFunctor
