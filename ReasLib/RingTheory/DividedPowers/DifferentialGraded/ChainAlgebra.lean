/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Commutative.Category
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Chain differential graded algebras with divided powers

This file owns the reusable chain-DGA compatibility structure and its morphisms. It is independent
of Tate resolutions: resolutions, base change, and homology descent all consume this layer.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace ChainDGAlgebra

variable {R : Type u} [CommRing R]

namespace DividedPowers

end DividedPowers

end ChainDGAlgebra

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

namespace Hom

end Hom

end DividedPowerChainAlgebra

namespace DividedPowerChainAlgebra

end DividedPowerChainAlgebra

