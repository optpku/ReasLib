/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import ReasLib.FieldTheory.Galois.IntegralClosure.FixedPoints
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.RingTheory.Invariant.FixedPoints.ResidueField
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

@[expose] public section

/-!
# Residue fields of fixed subalgebras in an integral closure

This leaf owns the base-to-fixed-subalgebra residue algebra.  The contraction to the base DVR is
canonical, while the induced residue-field algebra remains named data rather than a global instance.
@stack 0BU6
-/

universe u v w

open scoped Pointwise

namespace integralClosure.FixedPoints.ResidueField

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  [FiniteDimensional K L] [IsGalois K L]

-- Proof strategy: contract `m` first to the fixed subalgebra and then to `A`.  Rewrite this
-- iterated contraction using the canonical fixed-subalgebra inclusion and use the standard
-- integral-closure branch theorem identifying `m.under A` with
-- `IsLocalRing.maximalIdeal A`.

-- Proof strategy: identify the decomposition-fixed subalgebra as the integral closure in the
-- decomposition fixed field, then apply the decomposition-field residue theorem: the canonical
-- base residue map has trivial extension degree.  Rewrite that map as the algebra map of
-- `algebraOfBase` via `Ideal.ResidueField.algebraMap_algebraOfLiesOver`.

end integralClosure.FixedPoints.ResidueField
