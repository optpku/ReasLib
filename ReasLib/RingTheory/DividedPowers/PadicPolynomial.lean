/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.NumberTheory.Padics.Localization
public import ReasLib.RingTheory.DividedPowers.Padic
public import ReasLib.RingTheory.DividedPowers.Envelope.Universal
public import ReasLib.RingTheory.Ideal.Principal

@[expose] public section

noncomputable section

open DividedPowers

namespace PadicPolynomial

/-- The polynomial ring `P = ℤ_[p][x₁,…,x_r]`. -/
abbrev polynomialRing (p r : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial (Fin r) ℤ_[p]

/-- The coordinate ring `C = (ZMod p)[x₁,…,x_r]` of affine space over `𝔽_p`. -/
abbrev coordinateRing (p r : ℕ) [Fact p.Prime] : Type :=
  MvPolynomial (Fin r) (ZMod p)

/-- The presentation map `P → C`, reducing polynomial coefficients modulo `p`. -/
def modP (p r : ℕ) [Fact p.Prime] : polynomialRing p r →ₐ[ℤ_[p]] coordinateRing p r :=
  MvPolynomial.mapAlgHom (Algebra.ofId ℤ_[p] (ZMod p))

/-- The canonical polynomial divided power, computed using the unique quotient by `p`
on the principal ideal and set to zero outside it. -/
def primeDpow (p r n : ℕ) [Fact p.Prime] (x : polynomialRing p r) : polynomialRing p r := by
  classical
  exact if x ∈ Ideal.span {(p : polynomialRing p r)} then
    MvPolynomial.C ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
      (Function.invFun (fun a : polynomialRing p r ↦ (p : polynomialRing p r) * a) x) ^ n
  else 0

/-- The p-adic completion `D` of `P` as a `ℤ_[p]`-module. -/
abbrev completedRing (p r : ℕ) [Fact p.Prime] : Type :=
  AdicCompletion (Ideal.span {(p : ℤ_[p])}) (polynomialRing p r)

end PadicPolynomial
