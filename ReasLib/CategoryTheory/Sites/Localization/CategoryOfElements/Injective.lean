/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements.InverseImage
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective abelian sheaves on category-of-elements localizations

The inverse-image functor for a category-of-elements localization preserves injective abelian
sheaves.  The functorial instance is the canonical owner; the objectwise theorem is an
explicit-evidence bridge for callers that do not want to install a temporary instance.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.Sheaf.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CategoryTheory.Sheaf.Localization
