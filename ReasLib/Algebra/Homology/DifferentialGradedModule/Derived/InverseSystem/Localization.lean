/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Predicate
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# The derived category of differential graded module systems

This file defines `D(ℕ, A)` by localizing the single category of DG-module systems over
`A : SequentialInverseSystem (CochainDGAlgebra R)` at levelwise quasi-isomorphisms.  Stage evaluation descends from
this global localization to the usual derived category of modules over each `A n`.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived

variable {R : Type u} [CommRing R]

namespace Left

end Left

end DifferentialGradedModule.InverseSystem.Derived
