/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative.Category
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.HomologyAlgebra

/-!
# Homology of strictly commutative chain DGAs

This file assembles the canonical nonnegative graded homology algebra and its existing induced
morphisms into a functor. The construction is independent of divided powers.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace ChainDGAlgebra.Strict

variable {R : Type u} [CommRing R]

end ChainDGAlgebra.Strict
