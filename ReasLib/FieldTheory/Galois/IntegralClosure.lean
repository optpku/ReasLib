/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Invariant.Profinite
public import ReasLib.FieldTheory.Galois.KrullTopology

@[expose] public section

/-!
# Galois actions on integral closures

This file owns the reusable bridge from a possibly infinite Galois extension
of fraction fields to the induced profinite action on an integral closure.  It
uses Mathlib's canonical integral-closure action and does not install a second
action through `IsIntegralClosure.MulSemiringAction`.

@stack 0BRK
@stack 09EA
-/

open scoped Pointwise

universe u v w

namespace integralClosure

variable {A : Type u} {L : Type w}
variable [CommRing A] [Field L] [Algebra A L]

-- Proof strategy: derive `Algebra.IsAlgebraic A L` from the algebraic Galois extension `L / K`
-- through `IsFractionRing.comap_isAlgebraic_iff`, then apply
-- `IsIntegralClosure.isFractionRing_of_algebraic A (integralClosure A L)`; injectivity of
-- `algebraMap A L` follows from the two field embeddings and `IsScalarTower.algebraMap_eq`.

-- Proof strategy: install `isFractionRing_of_isGalois K`, use the canonical
-- `FieldExtension.IsGaloisGroup.of_isGalois` action on `L / K`, and apply
-- `IsGaloisGroup.of_isFractionRing` to descend the field action to the integral closure; its
-- integrality over `A` is the canonical `integralClosure` instance.

-- Proof strategy: use `continuousSMul_iff_stabilizer_isOpen`. For an element of the integral
-- closure, identify its stabilizer with the stabilizer of its coercion to `L`, then apply
-- `FieldExtension.stabilizer_isOpen_of_isIntegral` to its defining integrality proof.

-- Proof strategy: use the `Algebra.IsInvariant` instance supplied by `isGaloisGroup` together
-- with the discrete continuous action above, then apply
-- `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` to `q` and `q'`; reverse the
-- returned equality `q' = σ • q` to match this orientation.

end integralClosure
