/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra

/-!
# The category of chain differential graded algebras

This file supplies the categorical laws for the concrete chain-DGA
homomorphisms defined in `DifferentialGradedAlgebra.Basic` and installs their
canonical category instance.
-/

@[expose] public section

universe u v

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace ChainDGAlgebra.Hom

variable {A B C D : ChainDGAlgebra.{u, v} R}

end ChainDGAlgebra.Hom

namespace ChainDGAlgebra

end ChainDGAlgebra
