/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import ReasLib.RingTheory.Kaehler.DeRham
public import ReasLib.RingTheory.DividedPowers.PadicPolynomial
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# De Rham forms on polynomial rings over the p-adic integers

For a prime `p`, this file defines the degreewise `p`-adic completions of the
relative de Rham forms of a polynomial ring over `ℤ_[p]`. On the affine line it
defines the monomial forms `x^k` and `x^k dx` and the direct sum of the modules
`ℤ_[p] / nℤ_[p]` over positive integers `n`.

The file also defines the coefficients and polynomial partial sums of the one-form
series with terms `p^e x^(p^(2*e)-1) dx` and `p^e x^(p^e-1) dx` for positive
`e`. For the second series it gives finite tails divided by powers of `p` and
the partial sums of a formal primitive.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open KaehlerDifferential.DeRham

namespace PadicPolynomial

/-- Degree-`n` forms of `P` over `ℤ_[p]`, completed `p`-adically. -/
abbrev completedForm (p r n : ℕ) [Fact p.Prime] : Type :=
  AdicCompletion (Ideal.span {(p : ℤ_[p])}) (term ℤ_[p] (polynomialRing p r) n : Type)

/-- Completed degree-`n` forms as a `ℤ_[p]`-module. -/
def completedTerm (p r : ℕ) [Fact p.Prime] (n : ℕ) : ModuleCat.{0} ℤ_[p] :=
  ModuleCat.of ℤ_[p] (completedForm p r n)

/-- The monomial `x^k` as a degree-zero form on the line. -/
def powerZeroForm (p k : ℕ) [Fact p.Prime] : term ℤ_[p] (polynomialRing p 1) 0 :=
  basic ℤ_[p] (polynomialRing p 1) 0 (MvPolynomial.X (0 : Fin 1) ^ k) Fin.elim0

/-- The monomial form `x^k dx` on the line. -/
def monomialOneForm (p k : ℕ) [Fact p.Prime] : term ℤ_[p] (polynomialRing p 1) 1 :=
  basic ℤ_[p] (polynomialRing p 1) 1 (MvPolynomial.X (0 : Fin 1) ^ k)
    (fun _ ↦ MvPolynomial.X (0 : Fin 1))

/-- The summand `ℤ_[p] / nℤ_[p]` for `n > 0`. -/
abbrev torsionComponent (p : ℕ) [Fact p.Prime] (n : {k : ℕ // 0 < k}) : Type :=
  ℤ_[p] ⧸ Submodule.span ℤ_[p] {(n.1 : ℤ_[p])}

/-- The direct sum `⨁_{n > 0} ℤ_[p] / nℤ_[p]` that embeds into the line cokernel. -/
abbrev torsionSummand (p : ℕ) [Fact p.Prime] : Type :=
  DirectSum {k : ℕ // 0 < k} (torsionComponent p)

/-- Coefficient of `x^n dx` in `ω = ∑_{e > 0} p^e x^{p^{2e}-1} dx`. -/
def omegaCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  Finset.sum (Finset.range (n + 2)) fun e ↦
    if n + 1 = p ^ (2 * e) ∧ 0 < e then (p : ℤ_[p]) ^ e else 0

/-- Partial sums of `ω = ∑_{e > 0} p^e x^{p^{2e}-1} dx`. -/
def omegaPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : term ℤ_[p] (polynomialRing p 1) 1 :=
  Finset.sum (Finset.range N) fun e ↦
    (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (2 * (e + 1)) - 1)

/-- Coefficient of `x^n dx` in `η = ∑_{e > 0} p^e x^{p^e-1} dx`. -/
def etaCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  Finset.sum (Finset.range (n + 2)) fun e ↦
    if n + 1 = p ^ e ∧ 0 < e then (p : ℤ_[p]) ^ e else 0

/-- Partial sums of `η = ∑_{e > 0} p^e x^{p^e-1} dx`. -/
def etaPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : term ℤ_[p] (polynomialRing p 1) 1 :=
  Finset.sum (Finset.range N) fun e ↦
    (p : ℤ_[p]) ^ (e + 1) • monomialOneForm p (p ^ (e + 1) - 1)

/-- Finite `p^t`-root tail `∑_{e = t+1}^{N} p^{e-t} x^{p^e-1} dx` of `η`. -/
def etaRootPartial (p : ℕ) [Fact p.Prime] (t N : ℕ) :
    term ℤ_[p] (polynomialRing p 1) 1 :=
  Finset.sum (Finset.range (N + 1)) fun e ↦
    if t + 1 ≤ e then (p : ℤ_[p]) ^ (e - t) • monomialOneForm p (p ^ e - 1) else 0

/-- Partial sums of the would-be primitive `a + ∑_{e > 0} x^{p^e}`. -/
def etaPrimitivePartial (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (N : ℕ) : polynomialRing p 1 :=
  MvPolynomial.C a +
    Finset.sum (Finset.range N) fun e ↦ MvPolynomial.X (0 : Fin 1) ^ (p ^ (e + 1))

end PadicPolynomial
