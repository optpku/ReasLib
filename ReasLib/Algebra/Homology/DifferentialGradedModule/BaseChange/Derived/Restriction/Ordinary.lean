/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DegreeZero
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Base-Change Square in the Ordinary Derived Category

This leaf specializes the coefficient-DGA target of the derived restriction square to the
ordinary derived category of right modules over the coefficient ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace DifferentialGradedModule.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end DifferentialGradedModule.BaseChange
