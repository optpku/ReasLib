/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.JacobsonSpace

/-!
# Prime spectrum of a univariate polynomial ring over a field

Prime ideals, specializations, and Zariski-closed sets of `PrimeSpectrum k[X]`
are classified over a field `k`, with an algebraically closed refinement via
evaluation at scalars.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial

namespace Polynomial

variable {k : Type u} [Field k]

/-- The closed point of `PrimeSpectrum k[X]` obtained by pulling back the zero prime
along evaluation at `a : k`. -/
def closedPoint (a : k) : PrimeSpectrum k[X] :=
  PrimeSpectrum.comap (Polynomial.evalRingHom a) (⊥ : PrimeSpectrum k)

end Polynomial
