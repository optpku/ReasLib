/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import ReasLib.RingTheory.Depth

/-!
# Formal power series and module depth

This module re-exports inversion of univariate formal power series with invertible
constant coefficient and the local ring and discrete valuation ring structures for
series over local rings and fields, respectively. It also re-exports module depth
defined through the lengths of regular sequences in an ideal, with the maximal ideal
used in the local case.
-/

@[expose] public section

universe u

open scoped ENat

namespace PowerSeries

end PowerSeries
