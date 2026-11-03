/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential

/-!
# Shifted maps on homology

A homogeneous map of degree `k` that graded-commutes with the differential sends degree-`n`
cycles and homology classes to degree `n + k`.  The construction is made through an explicit
morphism between the corresponding Mathlib short complexes, with the Koszul sign placed on its
outer components.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R]

namespace ChainGradedAlgebra.HomogeneousMap

variable {A : ChainDGAlgebra.{u, v} R} {k n m : ℤ}

end ChainGradedAlgebra.HomogeneousMap

namespace ChainGradedAlgebra.Derivation

variable {A : ChainDGAlgebra.{u, v} R} {k n m : ℤ}

end ChainGradedAlgebra.Derivation
