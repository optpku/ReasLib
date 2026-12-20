/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Rank-two lexicographic Hahn valuation integers

The valuation ring of `k⟦ℤ ×ₗ ℤ⟧` for the order valuation associated to the
lexicographic product value group has finite prime spectrum and Krull dimension
strictly greater than one.
-/

@[expose] public section

universe u

namespace HahnSeries

/-- The multiplicative valuation on Hahn series `k⟦ℤ ×ₗ ℤ⟧` associated to the
additive order valuation of the lexicographic product group. -/
noncomputable def lexProdValuation (k : Type u) [Field k] :
    Valuation k⟦ℤ ×ₗ ℤ⟧ (Multiplicative (WithTop (ℤ ×ₗ ℤ))ᵒᵈ) :=
  (addVal (ℤ ×ₗ ℤ) k).toValuation

/-- The valuation ring of `k⟦ℤ ×ₗ ℤ⟧` for the rank-two lexicographic Hahn valuation. -/
noncomputable abbrev lexProdInteger (k : Type u) [Field k] :=
  (lexProdValuation k).integer

end HahnSeries
