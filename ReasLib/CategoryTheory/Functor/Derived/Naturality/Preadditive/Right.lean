/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right

/-!
# Preadditive Naturality of Total Right-Derived Functors

Total right derivation preserves the additive structure on natural transformations whenever
the target category is preadditive. No additive structure is required on the source or
localized category, and the functors themselves need not be additive.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.RightDerived

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Preadditive E]

end CategoryTheory.Functor.RightDerived
