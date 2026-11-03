/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudo-coherent ideal-power derived tensor systems

Over a Noetherian ring, pseudo-coherence supplies both Mittag-Leffler cohomology systems and the
comparison between their limits and the corresponding ideal-power quotient limits.
@stack 0EGV
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.HomologySystem

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end CategoryTheory.DerivedCategory.IdealPower.HomologySystem
