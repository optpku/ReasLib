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
# 15.68.0.2 (0AVI)

@stack 0AVI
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

/- 15.68.0.2: for an `R`-module `M` and a bounded-below cochain complex `K`, the
stupid filtration gives the target hyper-Ext spectral sequence
`E₁ᵖʸ = Extʸ_R(M, Kᵖ)` converging to `Extᵖ⁺ʸ_R(M, K)`. -/

/- The first-page identification `E₁ᵖʸ = Extʸ_R(M, Kᵖ)`. -/

/- Boundedness for `M[0] ∈ D⁻(R)` and a bounded-below representative `K`. -/

/- Convergence of the associated filtered complex to total Ext. -/

end CategoryTheory
