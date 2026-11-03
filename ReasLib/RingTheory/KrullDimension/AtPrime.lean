/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.DimensionLEOne

/-!
# Dimension-one prime localizations

This leaf records the elementary height-one consequences of a `Ring.DimensionLEOne` domain.
The declarations are phrased at the ideal and prime-spectrum owners so later localization and
valuation arguments can reuse them without importing a chapter file.
-/

@[expose] public section

universe u

namespace Ring.DimensionLEOne

end Ring.DimensionLEOne

namespace IsLocalization.AtPrime

end IsLocalization.AtPrime

end
