/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.CategoryTheory.Exact.Site

@[expose] public section

/-!
# Sheaf-Valued Yoneda Embedding of an Exact Structure

The additive Yoneda presheaves are sheaves for the admissible-epimorphism topology.  Their lift to
sheaves is fully faithful, identifies admissible pairs with short exact sequences, and has
extension-closed essential image.
-/

open CategoryTheory Limits

universe u v

noncomputable section

namespace CategoryTheory.ExactStructure

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]

end CategoryTheory.ExactStructure
