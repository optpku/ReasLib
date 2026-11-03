/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.Int.PrimeDirectSum

/-!
# Nonsplit locally split sequences

A short exact sequence of modules which does not split globally, but splits Zariski
locally on a principal-open cover.
-/

@[expose] public section

universe u

open CategoryTheory

/- Lemma 110.14.1: there exists a ring `R` and a nonsplit sequence of `R`-modules
which becomes split Zariski locally. -/

