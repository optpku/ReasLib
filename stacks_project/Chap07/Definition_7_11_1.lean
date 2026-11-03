/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Sites.Sheaf.MorphismCriteria
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F G : Sheaf J (Type w)} (φ : F ⟶ G)

/- Definition 7.11.1 (1) -/

/- Definition 7.11.1 (2) -/

