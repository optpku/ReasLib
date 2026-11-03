/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.NoetherDifferent

@[expose] public section

open scoped TensorProduct

universe u v

/- The reusable Noether-different data remains available through this compatibility module. -/
#check (KaehlerDifferential.noetherDifferent :
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B], Ideal B)

/- Its defining equation remains available through this compatibility module. -/

/- Its membership characterization remains available through this compatibility module. -/

