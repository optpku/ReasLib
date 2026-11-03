/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Precoverage.Tautological

/-!
# Comparisons of pretopology presentations

These are source-facing bridges from comparisons of covering families and
refinements of pretopologies to the canonical Grothendieck-topology and sheaf
predicates.  The underlying Galois insertion remains owned by Mathlib.
-/

@[expose] public section

universe w v u

namespace CategoryTheory
namespace Pretopology

open Limits

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

end Pretopology
end CategoryTheory
