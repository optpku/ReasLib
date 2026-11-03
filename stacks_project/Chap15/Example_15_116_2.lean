/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution.PowerSeries
import StacksCheckRecall

@[expose] public section

/-!
# Example 15.116.2: a purely inseparable extension of power-series DVRs

For a perfect field `k` of characteristic `p`, set `A = k[[X]]` and
`B = A[X^(1/p)]`.  The fraction field of `B` is used as the field `L` in
Definition 15.116.1.

@stack 09EP
-/

