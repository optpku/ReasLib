/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Duality
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-amplitude of the perfect derived dual

@stack 0H81
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.DerivedCategory.InternalHom
open CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.Perfect.Duality

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat A))]
variable [BraidedCategory (DerivedCategory (ModuleCat A))]

/- Proof strategy: choose the strictly perfect representative supplied by `hK`, identify
`selectedDual M K` through perfect duality with its termwise dual, and use `hamp` to place that
dual representative in the reversed support interval `[-b, -a]`. -/

end CategoryTheory.DerivedCategory.Perfect.Duality

end
