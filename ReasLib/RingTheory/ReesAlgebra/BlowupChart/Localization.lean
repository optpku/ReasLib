/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.ReesAlgebra.BlowupChart

/-!
# Localization of affine blowup charts

The affine chart `R[I / a]` embeds in `Rₐ`, and localizing the chart at the
image of `a` recovers `Rₐ`.  This file exposes the denominator-clearing API
used repeatedly by affine blowup calculations.
-/

@[expose] public section

noncomputable section

open scoped AffineBlowupChart

universe u

namespace AffineBlowupChart

variable {R : Type u} [CommRing R]

/-- The distinguished parameter as a denominator in the localization away from itself. -/
@[stacks 07Z3 "affine blowup chart localization denominator"]
def denominator (I : Ideal R) (a : I) : Submonoid.powers a.1 :=
  ⟨a.1, Submonoid.mem_powers a.1⟩

end AffineBlowupChart

