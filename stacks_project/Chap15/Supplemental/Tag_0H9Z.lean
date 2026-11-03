/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.LinearAlgebra.Dimension.FiniteRank
public import ReasLib.LinearAlgebra.Dimension.FractionRing

/-!
# Finite rank of a finite module over a domain
-/

@[expose] public section

open scoped Cardinal TensorProduct

universe u v

/- Lemma [Stacks 0H9Z] -/

#check (Module.finrank_fractionRing_tensor :
  ∀ (R : Type u) [CommRing R] [IsDomain R] (M : Type v)
    [AddCommGroup M] [Module R M],
    Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) = Module.finrank R M)
