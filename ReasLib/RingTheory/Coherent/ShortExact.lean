/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
public import ReasLib.RingTheory.Coherent.Operations

@[expose] public section

/-!
# Coherence and Short Exact Sequences

The three-out-of-three closure API for coherent modules in a short exact sequence.
-/

universe u v

open CategoryTheory

namespace CategoryTheory.ShortComplex

section

variable {R : Type u} [Ring R]
variable {S : ShortComplex (ModuleCat.{v} R)}

end

end CategoryTheory.ShortComplex
