/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bijective base change on ideal-power torsion modules

The main theorem upgrades compatible isomorphisms on all positive ideal-power
quotients to bijectivity of the canonical tensor unit on every ideal-power
torsion module.  The library-facing tensor orientation is `R' ⊗[R] M`; tensor
symmetry identifies it with the source's `M ⊗[R] R'`.

@stack 0BNK
-/

@[expose] public section

open scoped TensorProduct

universe u v w

section

variable {R : Type u} [CommRing R]
variable {R' : Type v} [CommRing R'] [Algebra R R']
variable (I : Ideal R)
variable {M : Type w} [AddCommMonoid M] [Module R M]

-- Proof strategy: rewrite `hM` through the elementwise positive-exponent criterion and use
-- `Submodule.iSup_eq_top` to place each element in its witnessed finite stage.

-- Proof strategy: unfold `Ideal.powerTorsion`; the defining torsion membership says every
-- element of the stage is killed by every scalar in `I ^ n`.

-- Proof strategy: apply `Submodule.eq_bot_iff` and expand generators of the ideal action;
-- every scalar action vanishes by `hJann`.

-- Proof strategy: show the two quotient maps agree pointwise after forgetting the algebra
-- structure, then transport injectivity and surjectivity across that equality.

-- Proof strategy: regard `T` as an `R ⧸ I ^ n`-module, rewrite scalar extension through the
-- bijective quotient algebra map, and use the tensor unit isomorphism over the quotient.

-- Proof strategy: prove bijectivity on every finite stage with
-- `tensorBaseChange_bijective_of_annihilator_pow_le_of_quotientMapBijective`, express `M`
-- as their supremum, and pass injectivity and surjectivity through the directed union.

end
