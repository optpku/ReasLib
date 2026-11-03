/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Basis

/-!
# Covering singleton replacements

This module records when replacing a finite fixed-target covering family by the singleton family
on the coproduct of its sources preserves the covering condition.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.Limits.FormalCoproduct.IsCovering

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Limits.FormalCoproduct.IsCovering
