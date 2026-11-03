/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.WeilCohomology.CoefficientFactors
import ReasLib.AlgebraicGeometry.WeilCohomology.Classical.Betti
import StacksCheckRecall

open CategoryTheory

/- Remark 45.11.5
Independence of intermediate coefficient-factor dimensions is the main open question. -/
@[stacks 0FI3] #check (WeilCohomology.CoefficientFactors.intermediateBettiNumbersIndependent :
    ∀ {A : Type} [CommRing A] {r : ℕ} (K : Fin r → Type) [∀ i, Field (K i)]
      (σ : ∀ i, A →+* K i) (hr : 0 < r) (hσ : Function.Bijective (RingHom.pi σ))
      (M : ℤ → ModuleCat A) [∀ n, Module.Finite A (M n)] (d : ℕ), Prop)

