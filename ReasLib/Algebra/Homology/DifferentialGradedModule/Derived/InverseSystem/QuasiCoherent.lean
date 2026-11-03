/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Transition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherent objects in the derived category of DG-module systems

For a global derived module system, the adjacent comparison is the adjoint of its original
`A (n + 1)`-linear transition.  These comparisons descend through the global localization.
Quasi-coherent objects are those for which every descended comparison is invertible.
-/

@[expose] public section

noncomputable section

universe u x

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.Derived
