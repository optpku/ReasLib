/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Category.ModuleCat.FlatResolution

/-!
# Lemma 15.67.6

@stack 066F
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 15.67.6 (1), tag `066F`: an `R`-module has Tor dimension at most `d` exactly when it has a
finite flat resolution of length at most `d`. -/

/- Lemma 15.67.6 (2): Tor dimension at most zero is flatness. -/

