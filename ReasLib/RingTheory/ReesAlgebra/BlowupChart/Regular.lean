/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization

/-!
# Nonzerodivisors in affine blowup charts

Nonzerodivisors of the base ring remain nonzerodivisors after mapping to an
affine blowup chart.
-/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

universe u

namespace AffineBlowupChart

variable {A : Type u} [CommRing A]

end AffineBlowupChart
