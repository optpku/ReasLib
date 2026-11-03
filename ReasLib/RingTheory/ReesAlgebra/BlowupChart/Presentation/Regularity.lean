/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Presentation
public import ReasLib.RingTheory.Sequence.Koszul.Regularity
import Mathlib.Tactic.CrossRefAttribute

/-!
# H1-regular presentations of affine blowup charts

For an H1-regular finite family, the canonical polynomial-quotient presentation
map to the affine blowup chart is bijective.

@stack 0BIQ
-/

@[expose] public section

noncomputable section

universe u

namespace AffineBlowupChart.Presentation.Tuple

variable {R : Type u} [CommRing R]

end AffineBlowupChart.Presentation.Tuple
