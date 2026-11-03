/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Submodule.Essential
import StacksCheckRecall

@[expose] public section

universe u v

variable {R : Type u} {N : Type v} [CommRing R] [AddCommGroup N] [Module R N]
variable (M : Submodule R N)

/- Lemma 47.2.4: A submodule `M` of an `R`-module `N` meets every nonzero submodule
nontrivially if and only if every nonzero `x : N` has a nonzero scalar multiple in `M`. -/

