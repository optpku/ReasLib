/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Sequential
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Localization
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.Transition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transition maps between derived evaluations of module systems

Every transition of an ordinary DG-module system descends through the global localization
`D(ℕ, A)`.  Restriction of scalars gives its linear form, and the extension-restriction
adjunction gives the canonical extension comparison used by quasi-coherent systems.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived

variable {R : Type u} [CommRing R]

namespace Restriction

end Restriction

namespace Left

end Left

end DifferentialGradedModule.InverseSystem.Derived
