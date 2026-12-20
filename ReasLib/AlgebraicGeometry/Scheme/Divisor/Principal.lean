/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Weil
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal Weil divisors

The principal Weil divisor of a function-field unit has, at each prime divisor, the corresponding
order of vanishing as its coefficient.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

section

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X]

/-- The generic-point stalks along prime divisors are discrete valuation rings. -/
class PrimeDivisorDiscreteValuationRings : Prop where
  /-- The stalk at the generic point of each prime divisor is a discrete valuation ring. -/
  isDiscreteValuationRing (Z : PrimeDivisor X) :
    IsDiscreteValuationRing (X.presheaf.stalk Z.genericPoint)

/-- Pointwise discrete-valuation-ring instances at prime-divisor generic points assemble into the
corresponding scheme-wide interface. -/
instance instPrimeDivisorDiscreteValuationRings
    [∀ Z : PrimeDivisor X, IsDiscreteValuationRing Z.genericPointStalk] :
    PrimeDivisorDiscreteValuationRings X where
  isDiscreteValuationRing Z :=
    inferInstanceAs (IsDiscreteValuationRing Z.genericPointStalk)

/-- The discrete-valuation-ring structure on the generic-point stalk of a prime divisor. -/
abbrev primeDivisorDiscreteValuationRing [h : PrimeDivisorDiscreteValuationRings X]
    (Z : PrimeDivisor X) :
    IsDiscreteValuationRing Z.genericPointStalk :=
  h.isDiscreteValuationRing Z

/-- The coefficient of the principal Weil divisor associated to a function-field unit, expressed
using discrete valuation rings at prime-divisor generic points. -/
@[stacks 0BE3]
def principalWeilDivisorCoeff
    (hDVR : ∀ Z : PrimeDivisor X, IsDiscreteValuationRing Z.genericPointStalk)
    (f : X.functionFieldˣ) (Z : PrimeDivisor X) : ℤ :=
  X.primeDivisorOrder Z f

/-- The coefficient of a principal Weil divisor is its prime-divisor order. -/
theorem principalWeilDivisorCoeff_def
    (hDVR : ∀ Z : PrimeDivisor X, IsDiscreteValuationRing Z.genericPointStalk)
    (f : X.functionFieldˣ) (Z : PrimeDivisor X) :
    principalWeilDivisorCoeff X hDVR f Z =
      X.primeDivisorOrder Z f :=
  rfl

/-- The DVR-based principal-divisor coefficient agrees with the order of vanishing on a locally
Noetherian integral scheme. -/
@[simp]
theorem principalWeilDivisorCoeff_eq_ord
    (hDVR : ∀ Z : PrimeDivisor X, IsDiscreteValuationRing Z.genericPointStalk)
    (f : X.functionFieldˣ) (Z : PrimeDivisor X) :
    principalWeilDivisorCoeff X hDVR f Z =
      X.ord (f : X.functionField) Z.genericPoint :=
  rfl

private theorem ord_eq_zero_of_isUnit_stalk (x : X) (a : X.presheaf.stalk x)
    (ha : IsUnit a) :
    X.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 := by
  by_cases hx : Order.coheight x = 1
  · letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) :=
      krullDimLE_of_coheight_le hx.le
    rw [ord_eq_ordHom_of_coheight_eq_one hx]
    change Multiplicative.toAdd
      ((Ring.ordFrac (X.presheaf.stalk x)
        (algebraMap (X.presheaf.stalk x) X.functionField a)).unzeroD 1) = 0
    simp [Ring.ordFrac_of_isUnit ha]
  · exact X.ord_eq_zero_of_coheight_neq_one hx _

end

section

private theorem primeDivisor_genericPoint_coheight {X : Scheme.{u}}
    (Z : PrimeDivisor X) : Order.coheight Z.genericPoint = 1 := by
  change Order.coheight ((irreducibleSetEquivPoints (α := X)) Z.support) = 1
  rw [Order.coheight_orderIso, Z.coheight_eq_one]

end

end AlgebraicGeometry.Scheme
