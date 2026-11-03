/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Triangulated
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Retracts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Retracts of relatively pseudo-coherent derived objects

Relative pseudo-coherence is stable under retracts because restriction to every polynomial
presentation preserves retract diagrams.

@stack 0676
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

namespace CategoryTheory.DerivedCategory

variable {R : Type u} {A : Type v}
variable [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]

local notation "DModA" => DerivedCategory (ModuleCat A)

namespace IsMPseudoCoherentRelativeTo

end IsMPseudoCoherentRelativeTo

namespace IsPseudoCoherentRelativeTo

end IsPseudoCoherentRelativeTo

end CategoryTheory.DerivedCategory
