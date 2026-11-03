/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of Cohomology-In Objects

This leaf isolates the colimit assumptions from the finite-limit and triangulated structure of
cohomology-in subcategories.
-/

@[expose] public section

noncomputable section

universe w u v

open CategoryTheory

namespace CategoryTheory

open Limits ObjectProperty

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace DerivedCategory.CohomologyIn

end DerivedCategory.CohomologyIn

end CategoryTheory
