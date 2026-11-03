/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.KernelAnnihilator
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 47.7.1: Let `f : R →+* S` be a surjective map of local rings. If `iota`
exhibits an `R`-module `E` as an injective hull of the residue field of `R`, then the
map induced by `iota` into the submodule of `E` annihilated by `RingHom.ker f` is an
injective hull of the residue field of `S` over `S`. -/

