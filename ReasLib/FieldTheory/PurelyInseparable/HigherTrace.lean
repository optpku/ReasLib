/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.ZMod.Basic
public import ReasLib.LinearAlgebra.Quotient.Descent

/-!
# Power basis for higher trace constructions

For prime `p` and a nontrivial `ℤ/pℤ`-algebra `R`, the quotient
`R[X]/(X ^ p - a)` has an `R`-basis given by the powers of the adjoined root
from degree zero through degree `p - 1`. This module supplies the private
power basis used to extract coefficients for higher traces.
-/

public section

noncomputable section

open Polynomial
open scoped TensorProduct

universe u

namespace PurelyInseparableTrace.Higher

variable (p : ℕ) (hp : p.Prime)
variable (Λ R : Type u) [CommRing Λ] [CommRing R]
variable [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
variable [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
variable (a : R)

/-- The power basis of `R[x]/(x ^ p - a)` used to extract coefficients in the higher trace. -/
private noncomputable def powerBasis :
    PowerBasis R (AdjoinRoot (X ^ p - C a)) :=
  AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hp.ne_zero)

variable {Λ R}
variable {S : Type u} [CommRing S] [Algebra R S] [Algebra Λ S]
variable [IsScalarTower Λ R S]

variable (p : ℕ) (hp : p.Prime)
variable (Λ R S : Type u) [CommRing Λ] [CommRing R] [CommRing S]
variable [Algebra (ZMod p) Λ] [Algebra (ZMod p) R] [Algebra Λ R]
variable [IsScalarTower (ZMod p) Λ R] [Nontrivial R]
variable [Algebra R S] [Algebra Λ S] [IsScalarTower Λ R S]
variable (a : R) (e : S ≃ₐ[R] AdjoinRoot (X ^ p - C a))

end PurelyInseparableTrace.Higher
