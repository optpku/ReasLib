/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Basic
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.Topology.Noetherian.Basic
public import ReasLib.Topology.Specialization.Dimension

@[expose] public section

/-!
# Catenarity and Dimension Functions

The local ring criterion identifies the source ring-theoretic catenarity
condition with the existing topological dimension-function owner.

@stack 0ECF
-/

universe u

namespace PrimeSpectrum

/-- The integer-valued Krull dimension of the quotient by a prime point.

The `unbotD`/`toNat` conversion is centralized here because
`IsDimensionFunction` is integer-valued, while `ringKrullDim` is
`WithBot ℕ∞`-valued. -/
@[stacks 0ECF "integer-valued prime-quotient Krull dimension"]
noncomputable def quotientKrullDim {A : Type u} [CommRing A] (p : PrimeSpectrum A) : ℤ :=
  (((ringKrullDim (A ⧸ p.asIdeal)).unbotD 0).toNat : ℤ)

end PrimeSpectrum

