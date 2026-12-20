/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.Family

/-!
# Adjoining an indexed family to a divided-power chain DGA

This file generalizes the one-cell API to a possibly infinite family of generators in one positive
degree.  The attaching family, generator family, differential equations, relative lift, and
finite-subset descent maps are explicit.  Forgetting the differential recovers the neutral graded
adjoining-family presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w x y

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

namespace Adjoin

namespace Family

variable  {d : ℕ+} {J : Type w}

namespace IsComparison

end IsComparison

namespace FiniteSubset

variable {I : Type w}

/-- The inclusion between the subtypes of two nested finite subsets. -/
def inclusion {E F : Finset I} (h : E ⊆ F) : E → F :=
  fun i ↦ ⟨i, h i.property⟩

end FiniteSubset

end Family

namespace Cell

variable  {d : ℕ+}

end Cell

namespace Family

end Family

end Adjoin

end DividedPowerChainAlgebra
