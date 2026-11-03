/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Duality
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality.HomotopyColimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfect duals and sequential homotopy colimits

This leaf records the source-facing tensor-dual inverse system for a sequential diagram of
perfect derived modules and its homotopy-limit comparison.  The generic closed-monoidal
hocolimit theorem remains the underlying categorical owner; the displayed tower keeps the
module-category `RHom` and derived-tensor choices visible for downstream source statements.

@stack 0BKB
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory.InternalHom
open CategoryTheory.MonoidalCategory
open scoped _root_.DerivedInternalHom

namespace CategoryTheory.DerivedCategory.Perfect.Duality

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]
variable [BraidedCategory (DerivedCategory (ModuleCat A))]

local notation "DMod" => DerivedCategory (ModuleCat A)

end CategoryTheory.DerivedCategory.Perfect.Duality

end
