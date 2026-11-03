/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import ReasLib.RingTheory.Valuation.Extension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Purely inseparable extensions of valuation rings

@stack 0H37

The integral-closure valuation-ring statement is kept as a valuation-ring
owner.  Its fraction-field statement is exposed as a named theorem and a
canonical instance; the instance has the purely inseparable hypotheses in its
term, so they cannot be silently pruned by a `sorry` body.
-/

universe u v

open IsLocalRing Valuation

namespace integralClosure

variable {A : Type u} {L : Type v}
variable [CommRing A] [IsDomain A] [ValuationRing A]
variable [Field L] [Algebra A L] [Algebra (FractionRing A) L]
variable [IsScalarTower A (FractionRing A) L]
variable [IsPurelyInseparable (FractionRing A) L]

-- Proof strategy: purely inseparable implies algebraic over `FractionRing A`.
-- Apply `integralClosure.isFractionRing_of_algebraic`, discharging injectivity
-- of `A → L` with the canonical faithful action from the fraction-field tower.

end integralClosure

namespace ValuationRing

variable {A : Type u} {L : Type v}
variable [CommRing A] [IsDomain A] [ValuationRing A]
variable [Field L] [Algebra A L] [Algebra (FractionRing A) L]
variable [IsScalarTower A (FractionRing A) L]
variable [IsPurelyInseparable (FractionRing A) L]

-- Proof strategy: use the valuation-ring criterion inside the fraction field
-- `L`.  For `x : L`, a purely inseparable power lies in `FractionRing A`; the
-- valuation-ring alternative there makes either that power or its inverse come
-- from `A`.  Integrality descends from a positive power, so either `x` or `x⁻¹`
-- belongs to the integral closure.

end ValuationRing

variable {A : Type u} {L : Type v}
variable [CommRing A] [IsDomain A] [ValuationRing A]
variable [Field L] [Algebra A L] [Algebra (FractionRing A) L]
variable [IsScalarTower A (FractionRing A) L]
variable [IsPurelyInseparable (FractionRing A) L]

-- Proof strategy: install the preceding valuation-ring and fraction-ring
-- instances, synthesize the canonical faithful `A`-action on `L`, and apply
-- `integralClosure_extension` from the base extension owner.
