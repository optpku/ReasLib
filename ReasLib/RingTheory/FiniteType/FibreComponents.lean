/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Irreducible

/-!
# Explicit finite-type fibre constructions

Finite-type domain maps whose closed fibres realize prescribed irreducible-component
behaviour over polynomial rings.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial MvPolynomial PrimeSpectrum

namespace ProductFibre

/-- The Laurent relation `X 0 * X 1 - 1` presenting `k[x, x⁻¹]`. -/
def relation (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k :=
  X 0 * X 1 - 1

/-- The domain `k[x, y] ⧸ (x y - 1)`, a finite-type presentation of `k[x, x⁻¹]`. -/
abbrev UnitRing (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {relation k}

/-- The polynomial ring in `n` variables, used for fibres with exactly `n` components. -/
abbrev ProductRing (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  MvPolynomial (Fin n) k

/-- The product of the indeterminates in `ProductFibre.ProductRing`. -/
def coord (k : Type u) [CommRing k] (n : ℕ) : MvPolynomial (Fin n) k :=
  ∏ i, X i

/-- The `k`-algebra map `k[x] → k[x, x⁻¹]` sending `Polynomial.X` to the class of `X 0`. -/
def algebraMapUnit (k : Type u) [CommRing k] :
    Polynomial k →ₐ[k] UnitRing k :=
  Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {relation k}) (X 0))

/-- The `k`-algebra map `k[x] → k[T_0, …, T_{n-1}]` sending `Polynomial.X` to
`ProductFibre.coord`. -/
def algebraMapProduct (k : Type u) [CommRing k] (n : ℕ) :
    Polynomial k →ₐ[k] ProductRing k n :=
  Polynomial.aeval (coord k n)

/-- The closed fibre `A / x A` of `ProductFibre.algebraMapUnit`. -/
abbrev closedFibreUnit (k : Type u) [CommRing k] : Type u :=
  UnitRing k ⧸ Ideal.span {algebraMapUnit k Polynomial.X}

/-- The closed fibre `A / x A` of `ProductFibre.algebraMapProduct`. -/
abbrev closedFibreProduct (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  ProductRing k n ⧸ Ideal.span {algebraMapProduct k n Polynomial.X}

end ProductFibre

namespace AllClosedFibres

/-- The image of `Polynomial.X` in `k[s, t]`: `ST (ST + 1)` in characteristic `2`,
and `(ST) ^ 2` otherwise. -/
def coord (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k :=
  let u := X 0 * X 1
  if ringChar k = 2 then u * (u + 1) else u ^ 2

/-- The domain `k[s, t]` of the universally reducible-fibre construction. -/
abbrev Ring (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k

/-- The `k[x]`-algebra map sending `Polynomial.X` to `AllClosedFibres.coord`. -/
def algebraMap (k : Type u) [CommRing k] : Polynomial k →ₐ[k] Ring k :=
  Polynomial.aeval (coord k)

/-- The closed fibre `A / (x - α) A` of `AllClosedFibres.algebraMap`. -/
abbrev closedFibre (k : Type u) [CommRing k] (α : k) : Type u :=
  Ring k ⧸ Ideal.span {algebraMap k (Polynomial.X - Polynomial.C α)}

end AllClosedFibres

namespace OriginFibre

/-- The domain `k[u, v, w]` of the exceptional-origin construction. -/
abbrev Ring (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k

/-- The map `k[x, y] → k[u, v, w]` sending `(x, y)` to `(u v, u w)`. -/
def algebraMap (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] Ring k :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    if i = 0 then X (0 : Fin 3) * X 1 else X (0 : Fin 3) * X 2

/-- The closed fibre `A / (x - α, y - β) A` of `OriginFibre.algebraMap`. -/
abbrev closedFibre (k : Type u) [CommRing k] (α β : k) : Type u :=
  Ring k ⧸
    Ideal.span
      {algebraMap k (X 0 - MvPolynomial.C α), algebraMap k (X 1 - MvPolynomial.C β)}

end OriginFibre
