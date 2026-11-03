/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Transition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cross-index morphisms of global left derived module systems

A cross-index morphism from `N` at stage `j` to `N'` at stage `i ≤ j` is a morphism in the
derived category over the later opposite DGA, with the earlier object restricted along the DGA
transition. These morphisms compose using the canonical coherence of derived restriction.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived.Left

variable {R : Type u} [CommRing R]

namespace HomOver

end HomOver

end DifferentialGradedModule.InverseSystem.Derived.Left
