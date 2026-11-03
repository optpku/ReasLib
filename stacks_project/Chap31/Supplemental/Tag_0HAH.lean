/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Rank.Pullback
import StacksCheckRecall

/-!
# Lemma [Stacks 0HAH]

The cardinal generic rank of a quasi-coherent module on an integral scheme is
invariant under pullback along a dominant morphism of integral schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma [Stacks 0HAH]
Dominant pullback between integral schemes preserves the cardinal generic rank
of every quasi-coherent module.
-/

