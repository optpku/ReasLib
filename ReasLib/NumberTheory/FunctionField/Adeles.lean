/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Adeles and Weil covectors of a one-variable function field

Places of `K / k` are discrete valuation rings of `K` containing `k`. The adele
ring is the restricted product of the completions `K_v` at all such places,
including the place at infinity relative to any affine model. A covector is a
`k`-linear map on the adele ring vanishing on `A(D)` for some divisor `D`.
-/

@[expose] public section

open IsDedekindDomain
open scoped RestrictedProduct RatFunc

noncomputable section

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

namespace FunctionField

/-- A place of a one-variable function field `K / k` is a discrete valuation
subring of `K` containing the constants `k`. -/
structure Place where
  valuationSubring : ValuationSubring K
  containsConstants : ∀ x : k, algebraMap k K x ∈ valuationSubring
  isDiscreteValuationRing : IsDiscreteValuationRing valuationSubring

namespace Place

/-- Construct a place from a discrete valuation subring of `K` containing `k`. -/
def ofValuationSubring (A : ValuationSubring K)
    (containsConstants : ∀ x : k, algebraMap k K x ∈ A)
    (isDiscreteValuationRing : IsDiscreteValuationRing A) : Place k K where
  valuationSubring := A
  containsConstants := containsConstants
  isDiscreteValuationRing := isDiscreteValuationRing

end Place

/-- The valuation ring of a place is a Dedekind domain. -/
theorem Place.isDedekindDomain (v : Place k K) :
    IsDedekindDomain v.valuationSubring := by
  exact @IsPrincipalIdealRing.isDedekindDomain v.valuationSubring _ inferInstance
    (@IsDiscreteValuationRing.toIsPrincipalIdealRing v.valuationSubring _ inferInstance
      v.isDiscreteValuationRing)

/-- The maximal ideal of the valuation ring at a place, as a height-one prime. -/
abbrev Place.maximalIdeal (v : Place k K) : HeightOneSpectrum v.valuationSubring :=
  @IsDiscreteValuationRing.maximalIdeal v.valuationSubring _ _ v.isDiscreteValuationRing

/-- The completion `K_v` of `K` at a place. -/
abbrev Place.completion (v : Place k K) :=
  @HeightOneSpectrum.adicCompletion v.valuationSubring _ (Place.isDedekindDomain k K v)
    K _ _ _ (Place.maximalIdeal k K v)

/-- The integer ring `O_v` in the local completion `K_v`. -/
abbrev Place.completionIntegers (v : Place k K) :=
  @HeightOneSpectrum.adicCompletionIntegers v.valuationSubring _ (Place.isDedekindDomain k K v)
    K _ _ _ (Place.maximalIdeal k K v)

/-- The local lattice `π_v ^ (-n) O_v` in the completion at a place. -/
def Place.powCompletionIntegers (v : Place k K) (n : ℤ) : Set (Place.completion k K v) :=
  {x : Place.completion k K v | Valued.v x ≤ WithZero.exp n}

/-- The adele ring of `K / k` is the restricted product of all local completions. -/
abbrev AdeleRing :=
  Πʳ v : Place k K, [Place.completion k K v, Place.completionIntegers k K v]

namespace AdeleRing

end AdeleRing

/-- A divisor on the places of `K / k` is a finitely supported integer combination. -/
abbrev Divisor := Place k K →₀ ℤ

/-- The lattice `A(D)` of adeles with the prescribed local valuation bounds. -/
def adeleOf (D : Divisor k K) : Set (AdeleRing k K) :=
  {a : AdeleRing k K |
    ∀ v : Place k K, a v ∈ Place.powCompletionIntegers k K v (D v)}

end FunctionField
