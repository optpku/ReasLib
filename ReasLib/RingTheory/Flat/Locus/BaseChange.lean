/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.Flat.Locus.Closed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of closed subsets in flatness loci

Stability of closed-subset flatness conditions under tensor-product base change.
-/

@[expose] public section

open PrimeSpectrum
open scoped TensorProduct

universe u v w x

namespace Ideal.FlatLocus

variable {R : Type u} {S : Type v} {M : Type w} {R' : Type x}
variable [CommRing R] [CommRing S] [CommRing R'] [Algebra R S] [Algebra R R']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

-- Local instance justification (instance diamond): select the canonical target-side algebra
-- structure on the tensor-product base change.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

-- Local declaration justification (source-local notation): name the tensor-product target ring in the paired base-change theorem signatures.
local notation "S'" => S ⊗[R] R'
-- Local declaration justification (source-local notation): name the corresponding base-changed module using the selected target-side scalar path.
local notation "M'" => S' ⊗[S] M

section TensorTower

variable {R'' : Type*} [CommRing R'']
variable [Algebra R R''] [Algebra R' R''] [IsScalarTower R R' R'']

-- Local declaration justification (source-local notation): name the source tensor-product ring in the paired tensor-tower theorem signatures.
local notation "S₁" => S ⊗[R] R'
-- Local declaration justification (source-local notation): name the target tensor-product ring determined by the selected scalar-tower path.
local notation "S₂" => S ⊗[R] R''
-- Local declaration justification (source-local notation): name the source base-changed module in the paired tensor-tower theorem signatures.
local notation "M₁" => S₁ ⊗[S] M
-- Local declaration justification (source-local notation): name the target base-changed module using the selected scalar-tower path.
local notation "M₂" => S₂ ⊗[S] M

end TensorTower

end Ideal.FlatLocus
