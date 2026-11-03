/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc
public import ReasLib.CategoryTheory.DerivedCategory.Colimit.Sequential.Transport
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Colimit of the Brutal Truncation Diagram

This leaf contains only the passage from the ordinary brutal truncation
diagram to its homotopy-colimit statement in the derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc.Colimit.Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A]
  [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]

end CategoryTheory.CochainComplex.Brutal.Trunc.Colimit.Derived
