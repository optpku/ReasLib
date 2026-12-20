/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Depth

/-!
# Quotient maps for two ideals

For ideals `p` and `q` of a commutative ring `R`, `Ideal.quotientProdMk`
sends an element of `R` to its pair of residue classes in `R ⧸ p` and
`R ⧸ q`. The map `Ideal.quotientSupSub` takes the difference of those
classes after passing to `R ⧸ (p + q)`. Its kernel consists of the pairs
whose images agree in this common quotient. These maps apply in particular
when `p` and `q` are minimal primes.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory
open scoped ENat

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The canonical map from `R` to the product of the quotients by two ideals. -/
def quotientProdMk (p q : Ideal R) : R →ₗ[R] (R ⧸ p) × (R ⧸ q) :=
  LinearMap.prod p.mkQ q.mkQ

/-- The canonical difference map from two ideal quotients to the quotient by their sum. -/
def quotientSupSub (p q : Ideal R) : (R ⧸ p) × (R ⧸ q) →ₗ[R] R ⧸ (p + q) :=
  (Quotient.factorₐ R le_sup_left).toLinearMap.coprod
    (-(Quotient.factorₐ R le_sup_right).toLinearMap)

end Ideal
