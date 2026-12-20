/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.CrossRefAttribute

/-!
# Free modules of rank one

The property in this file does not choose a basis: a bundled module is free of rank one when it
is isomorphic to the tensor unit.  This categorical formulation is stable under isomorphism and
is the right input for tensor, finiteness, and rank calculations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CategoryTheory.ModuleCat

variable (R : Type u) [CommRing R]

/-- Bundled modules which are isomorphic to the tensor unit, equivalently free modules of rank
one without a chosen basis. -/
@[stacks 0GTA "free rank-one module property"]
def freeRankOne : ObjectProperty (ModuleCat R) :=
  fun L => IsIsomorphic L (𝟙_ (ModuleCat R))

namespace freeRankOne

variable {R}

end freeRankOne

end CategoryTheory.ModuleCat
