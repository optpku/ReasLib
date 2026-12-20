/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.MonoidLocalization.Maps
public import Mathlib.RingTheory.Localization.FractionRing
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.LinearAlgebra.Quotient.Map
public import ReasLib.Algebra.Module.Length
import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Swap
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero
import ReasLib.Algebra.Module.End.FiniteLength
import ReasLib.Algebra.Module.FiniteLength.Determinant.Functoriality
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.RingTheory.LocalRing.TameSymbol.Factorization

@[expose] public section

/-!
# Tame symbols on total fraction rings from integral factorizations

The scalar-quotient determinant on nonzerodivisors is extended in each variable along the
group localization presenting the units of a total fraction ring.
-/

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace TameSymbol.Total

/-- A unit of a commutative ring, regarded as a nonzerodivisor. -/
def unitNonzero (A : Type u) [CommRing A] : Aˣ →* A⁰ where
  toFun u := ⟨u, u.isUnit.mem_nonZeroDivisors⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (A : Type u) (K : Type v) [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] [CommRing K] [Algebra A K] [IsFractionRing A K]

/-- The algebra map sends each nonzerodivisor to its canonical unit in a total fraction ring. -/
noncomputable def mapNonzero : A⁰ →* Kˣ :=
  IsUnit.liftRight ((algebraMap A K).toMonoidHom.domRestrict A⁰) fun a ↦
    IsLocalization.map_units K a

end TameSymbol.Total
