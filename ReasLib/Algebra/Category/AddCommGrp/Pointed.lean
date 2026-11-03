/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.ConcreteCategory.Forget

/-!
# Abelian groups as pointed types

An abelian group is pointed by its zero element, compatibly with group homomorphisms.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AddCommGrpCat

end AddCommGrpCat

end
