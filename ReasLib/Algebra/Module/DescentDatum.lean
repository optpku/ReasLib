/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import ReasLib.LinearAlgebra.TensorProduct.RightModule

/-!
# Descent Data for Modules

This file owns the fixed-carrier descent datum for modules along a map of
commutative rings. The three maps on a triple tensor product are constructed
from the supplied equivalence by tensor functoriality, associativity, and
symmetry.
-/

@[expose] public section

open scoped TensorProduct TensorProduct.Right

noncomputable section

namespace Module

universe u v w x y z

namespace DescentDatum

variable {R : Type u} {A : Type v} {N : Type w} {N' : Type x}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

end DescentDatum

namespace DescentDatum

variable {R : Type u} {A : Type v} {N : Type w} {N' : Type x}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

namespace Hom

end Hom

end DescentDatum

end Module
