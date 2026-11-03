/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.Adic.RatFuncPowerSeries
import StacksCheckRecall

/-!
# Example 15.40.2 (07EM)

The first five recalls expose the explicit geometrically regular local hypersurface with purely
inseparable residue field.  The final recall is the related rational-function shift into a power
series ring.

@stack 07EM
-/

@[expose] public section

universe u

/- Example 15.40.2 (1): the hypersurface localization is local. -/

/- Example 15.40.2 (2): the hypersurface localization is formally smooth over the ground field. -/

/- Example 15.40.2 (3): the hypersurface localization is geometrically regular. -/

/- Example 15.40.2 (4): its residue field is purely inseparable over the ground field. -/

/- Example 15.40.2 (5): the ground-field map is formally smooth for the maximal-ideal-adic
topology. -/

/- The concrete rational-function shift and its value on the distinguished generator. -/
#check @RatFunc.PowerSeriesShift.map
#check @RatFunc.PowerSeriesShift.map_X

/- Example 15.40.2 (6): the shift `s ↦ t + x` into the power series ring over a perfect
closure is formally smooth for the maximal-ideal-adic topology. -/

