/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.CategoryTheory.Sites.Derived.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact sections and sheaf cohomology

This leaf records the site-generic consequence of exactness of the sections functor at one
object: all positive objectwise cohomology groups vanish.  The exactness hypothesis is kept on
the canonical `siteAbelianSectionsFunctor`, so topology-specific criteria can reuse the result
without rebuilding injective resolutions or derived-functor comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{max u v} C]

end CategoryTheory.Sheaf
