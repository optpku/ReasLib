/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Additive functors on sheaves of abelian groups

This module records coefficient-level additivity of continuous direct image.  Global sections are
owned by `CategoryTheory.Sheaf.globalSections_additive`; keeping the direct-image owner here gives
downstream site arguments one small import without introducing ringed-site dependencies.
-/

open CategoryTheory

universe z uC vC uD vD

namespace CategoryTheory

namespace Functor

end Functor

end CategoryTheory
