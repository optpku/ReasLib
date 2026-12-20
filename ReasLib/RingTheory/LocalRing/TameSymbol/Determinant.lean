/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.MonoidLocalization.Maps
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.LinearAlgebra.Quotient.Map
public import ReasLib.Algebra.Module.Length
import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Swap

@[expose] public section

/-!
# The tame symbol of a one-dimensional Noetherian local domain

The integral determinant is extended in each variable from the nonzerodivisors of the
domain to the units of an arbitrary chosen fraction field.
-/

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace TameSymbol

variable (A : Type u) (K : Type v) [CommRing A] [IsDomain A] [IsLocalRing A]
  [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The algebra map sends nonzerodivisors of `A` canonically to units of its fraction field
`K`. -/
noncomputable def mapNonzero : A⁰ →* Kˣ :=
  (nonZeroDivisorsEquivUnits : K⁰ ≃* Kˣ).toMonoidHom.comp <|
    ((algebraMap A K).toMonoidHom.domRestrict A⁰).codRestrict K⁰ fun a ↦
      map_mem_nonZeroDivisors (algebraMap A K) (IsFractionRing.injective A K) a.property

end TameSymbol
