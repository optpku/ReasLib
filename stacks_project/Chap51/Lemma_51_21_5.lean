/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.IdealPower
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ModuleTor

universe u

/- Lemma 51.21.5: if `t` bounds the number of generators of an ideal `I` in a
Noetherian ring `A`, then one power of `I` annihilates
`Tor⁽i⁾[A](M, (A ⧸ (I ^ q)))` for every `A`-module `M`, every `i > t`, and every `q`. -/

