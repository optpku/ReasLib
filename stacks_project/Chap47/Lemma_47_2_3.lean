/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap47.Definition_47_2_1_Essential
public import ReasLib.Algebra.Category.ModuleCat.FilteredColimit.Essential
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

/- Lemma 47.2.3: A compatible family of essential injections from a fixed module into a
filtered diagram of modules induces an essential injection into the apex of any colimit cocone. -/

