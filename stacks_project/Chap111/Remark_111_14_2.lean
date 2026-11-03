/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.OrdinaryDoublePoint
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open MvPowerSeries QuadraticMap

/- Remark 111.14.2 (1): a singularity on a curve over a field `k` is called an ordinary double
point when its complete local ring has the finite-separable power-series quotient presentation
captured by `IsOrdinaryDoublePointRing`. -/
@[stacks 02DN] #check
  (IsOrdinaryDoublePointRing :
    ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A], Prop)

/- Remark 111.14.2 (2): isomorphism classes of these rings are indexed by equivalent pairs. -/

