/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra.Functor
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra.Representative
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra

/-!
# Divided powers on homology

This file constructs the descent of compatible divided powers along a surjective morphism from a
positive-acyclic chain DGA. The target is the canonical graded algebra on Mathlib homology modules,
and the induction predicate records the representative formula for every chain-level lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra

namespace DividedPowerChainAlgebra.Hom

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra.Hom
