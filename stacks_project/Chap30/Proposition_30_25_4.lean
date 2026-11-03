/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Proposition 30.25.4: if `A` is Noetherian and `I`-adically complete and `f : X ⟶ Spec(A)` is
proper, then the coherent-completion functor `Coh(𝒪_X) ⥤ Coh(X, I 𝒪_X)` from (30.23.3.1)
is an equivalence. The explicit-argument marker preserves every quantified instance hypothesis
in the checked type. -/

