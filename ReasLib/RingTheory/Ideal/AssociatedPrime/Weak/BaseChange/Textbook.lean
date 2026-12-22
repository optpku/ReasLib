/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.Algebra.Module.Torsion.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Localization

/-!
# The textbook tensor model for weakly associated primes

@stack 05CC
@stack 0CUB

The canonical scalar-extension owner is `(R ⊗[k] K) ⊗[R] M`. This leaf
provides the source-facing model `M ⊗[k] K` through Mathlib's scoped
right-factor tensor actions. The scopes are deliberately opt-in, so importing
this file never installs competing global algebra or module instances.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right TensorProduct.Right

universe u v w x

namespace weaklyAssociatedPrimes.BaseChange.Textbook

variable {k : Type u} [Field k]
variable {K : Type v} [Field K] [Algebra k K]
variable {R : Type w} [CommRing R] [Algebra k R]
variable {M : Type x} [AddCommGroup M] [Module R M]
variable [Module k M] [IsScalarTower k R M]

-- Local declaration justification (source-local notation): these aliases retain
-- the two canonical tensor models in the source-facing comparison; the tensor
-- scopes remain explicit and no competing instances are installed here.
local notation "Rₖ" => R ⊗[k] K
local notation "Mₖ" => Rₖ ⊗[R] M

/-- The source tensor `M ⊗[k] K` and canonical owner `(R ⊗[k] K) ⊗[R] M`
are canonically isomorphic as additive groups. -/
@[stacks 0CUB "textbook/canonical tensor comparison"]
noncomputable def toOwnerAddEquiv : M ⊗[k] K ≃+ Mₖ :=
  ((Algebra.IsPushout.cancelBaseChange k K R Rₖ M).toAddEquiv.trans
    (TensorProduct.comm k K M).toAddEquiv).symm

end weaklyAssociatedPrimes.BaseChange.Textbook

namespace weaklyAssociatedPrimes.BaseChange.Textbook

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end weaklyAssociatedPrimes.BaseChange.Textbook
