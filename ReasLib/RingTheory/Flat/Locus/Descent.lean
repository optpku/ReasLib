/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.Fiber
public import ReasLib.RingTheory.Flat.Locus.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent of closed-subset flatness loci

This file owns local flatness descent along a tensor-product square and the induced descent of a
closed-subset flatness condition.

@stack 05LL
@stack 05LS
-/

@[expose] public section

open PrimeSpectrum
open scoped TensorProduct

universe u v w x

variable {R : Type u} {S : Type v} {M : Type w} {R' : Type x}
variable [CommRing R] [CommRing S] [CommRing R'] [Algebra R S] [Algebra R R']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

-- Local instance justification (instance diamond): select the canonical target-side algebra
-- structure on the tensor-product base change.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "S'" => S ⊗[R] R'
local notation "M'" => S' ⊗[S] M

namespace Module.Flat

end Module.Flat

namespace Ideal.FlatLocus

end Ideal.FlatLocus
