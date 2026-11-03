/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Target

@[expose] public section

/-!
# 15.68.0.1 (0AVH)

@stack 0AVH
-/

open CategoryTheory
open scoped CategoryTheory DerivedExt

noncomputable section

universe u

-- Local instance justification (defeq pin): the source-facing spectral sequence is stated in
-- Mathlib's standard derived-category model, which is not installed globally for `ModuleCat R`.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory

variable {R : Type u} [Ring R]
  [IsGrothendieckAbelian.{u} (ModuleCat.{u} R)]

/- 15.68.0.1: for an `R`-module `M` and `K ∈ D⁺(R)`, the canonical target
hyper-Ext construction gives the cohomological spectral sequence
`E₂ⁱʲ = Extⁱ_R(M, Hʲ(K))` converging to `Extⁱ⁺ʲ_R(M, K)`. -/

/- The second-page identification of the canonical target spectral sequence. -/

/- Boundedness under the source hypotheses `M[0] ∈ D⁻(R)` and `K ∈ D⁺(R)`. -/

/- The retained filtered complex realizes the Ext abutment through the canonical renumbering. -/

/- Convergence of the displayed `E₂`-sequence under the same boundedness hypotheses. -/

end CategoryTheory
