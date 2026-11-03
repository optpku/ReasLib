/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPowerSeries.TorsionModule
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 51.18.1: Let `k` be a field of characteristic zero, let `d ≥ 1`, and put
`A = MvPowerSeries (Fin d) k`. If the `A`-module `M` is power torsion for the maximal
ideal and has additive operators satisfying the Leibniz rule for every formal partial
derivative, then `M` is isomorphic to a direct sum of copies of an injective hull `E`
of the residue field. -/

