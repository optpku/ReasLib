/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Resolution

/-!
# Lemma 15.55.8: injective character-module targets

@stack 01DC

The construction and injectivity theorem are valid for arbitrary rings.  They are owned by
`CharacterModule.Resolution`; this file is the source-facing recall.
-/

@[expose] public section

open CategoryTheory

universe u v

/- Lemma 15.55.8 (Stacks `01DC`): for `J(M) = CharacterModule (F (CharacterModule M))`,
the module `J(M)` is injective. -/
/- The same target is available as an injective categorical object. -/
