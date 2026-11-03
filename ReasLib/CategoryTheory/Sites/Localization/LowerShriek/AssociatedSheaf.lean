/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor.sheafPullbackConstruction

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [h_locallySmall : LocallySmall.{w} C]

include h_locallySmall

