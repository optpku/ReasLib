/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.Countable
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coproducts in Derived Categories

This leaf contains only the countable `AB4` specialization.  The shape-generic exact-coproduct
API is owned by `ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u uI

namespace CategoryTheory.DerivedCategory.Coproduct

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.DerivedCategory.Coproduct
