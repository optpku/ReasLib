/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.StrictHenselization
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

/- Lemma 58.11.4: for a normal local ring `A` with `X = Spec A`, a strict
henselization `Ash` of `A`, and fraction fields `K`, `Ksh` of `A` and `Ash`,
the sequence `π₁(Spec Ksh) → π₁(Spec K) → π₁(X) → 1` is exact in the sense of
Lemma 58.4.3 (1). -/

