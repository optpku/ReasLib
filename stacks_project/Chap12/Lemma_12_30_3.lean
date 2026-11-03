/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Biproduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uI vI uC vC

variable {I : Type uI} [Category.{vI} I] [IsFiltered I]
variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]

variable [IsIdempotentComplete C] (F G : I ⥤ C)

/- Lemma 12.30.3 [0A2G]: a pointwise binary biproduct of filtered diagrams into an additive,
idempotent-complete category is essentially constant exactly when both summands are. -/

/- The forward-independent construction is available separately: two essentially constant
filtered diagrams have an essentially constant pointwise binary biproduct. -/

/- The shared owner supplies the cofiltered dual at the same abstraction layer. -/

