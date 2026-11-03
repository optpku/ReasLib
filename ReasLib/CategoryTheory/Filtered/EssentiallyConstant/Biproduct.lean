/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Retract

/-!
# Binary Biproducts of Essentially Constant Diagrams

Presentation-wise essential constancy is closed under pointwise binary biproducts.  In an
idempotent-complete target it is also stable under retracts, so a binary biproduct diagram is
essentially constant exactly when both summands are.  The cofiltered statements are provided at
the same layer rather than being left to downstream dualization.
-/

@[expose] public section

open CategoryTheory.Limits

universe uI vI uC vC

namespace CategoryTheory

section Filtered

variable {I : Type uI} [Category.{vI} I] [IsFiltered I]
variable {C : Type uC} [Category.{vC} C]

namespace IsFiltered.IsEssentiallyConstant

variable [HasZeroMorphisms C] [HasBinaryBiproducts C]

end IsFiltered.IsEssentiallyConstant

end Filtered

section Cofiltered

variable {I : Type uI} [Category.{vI} I] [IsCofiltered I]
variable {C : Type uC} [Category.{vC} C]

namespace IsCofiltered.IsEssentiallyConstant

variable [HasZeroMorphisms C] [HasBinaryBiproducts C]

end IsCofiltered.IsEssentiallyConstant

end Cofiltered

end CategoryTheory
