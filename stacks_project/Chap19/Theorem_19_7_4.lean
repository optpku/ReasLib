/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/- Theorem 19.7.4 (1): abelian sheaves on a site have enough injectives. -/

/- Theorem 19.7.4 (2): the injective embeddings can be chosen functorially. -/

