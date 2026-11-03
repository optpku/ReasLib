/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap20.Lemma_20_50_5
public import stacks_project.Chap36.Lemma_36_13_4
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyDetection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Lemma 36.13.5 (1): for a perfect object on a quasi-compact quasi-separated scheme,
there is a finite cohomological window whose vanishing detects vanishing of morphisms
from that object to any object of `D_QCoh(𝒪_X)`. -/

/- Lemma 36.13.5 (2): derived Ext from a perfect object to a bounded object of
`D_QCoh(𝒪_X)` vanishes outside a finite interval of integer degrees. -/

end AlgebraicGeometry.Scheme.DerivedQCoh
