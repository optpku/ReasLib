/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Ring.NNRat
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import ReasLib.RingTheory.Topology.WeaklyAdmissible
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import ReasLib.RingTheory.Valuation.RankOneAdic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Topology.Adic.Hom

/-!
# Nonnegative rational-exponent series

The ring of series `∑ a_α t^α` with `α ∈ ℚ≥0` and only finitely many
nonzero coefficients of exponent `≤ n` for each `n : ℕ`, realized as a
subring of `HahnSeries ℚ≥0 κ`.
-/

@[expose] public section

noncomputable section

universe u

open HahnSeries IsLocalRing

/-- Nonnegative rational addition inherits ordered cancellation from rational addition. -/
instance NNRat.instIsOrderedCancelAddMonoid : IsOrderedCancelAddMonoid ℚ≥0 :=
  Nonneg.isOrderedCancelAddMonoid (α := ℚ)

/-- The ring of nonnegative rational-exponent series with coefficients in `κ`
whose support is finite on each initial interval `Set.Iic (n : ℚ≥0)`. -/
def RationalExponentSeries (κ : Type u) [CommRing κ] : Subring (HahnSeries ℚ≥0 κ) where
  carrier := {f | ∀ n : ℕ, (f.support ∩ Set.Iic (n : ℚ≥0)).Finite}
  add_mem' := by
    intro left right leftFinite rightFinite cutoff
    apply ((leftFinite cutoff).union (rightFinite cutoff)).subset
    intro exponent membership
    rcases HahnSeries.support_add_subset left right membership.1 with inLeft | inRight
    · exact Or.inl ⟨inLeft, membership.2⟩
    · exact Or.inr ⟨inRight, membership.2⟩
  zero_mem' := by
    intro cutoff
    simp
  mul_mem' := by
    intro left right leftFinite rightFinite cutoff
    apply ((leftFinite cutoff).image2 (· + ·) (rightFinite cutoff)).subset
    intro exponent membership
    rcases HahnSeries.support_mul_subset membership.1 with
      ⟨leftExponent, inLeft, rightExponent, inRight, rfl⟩
    exact Set.mem_image2.mpr ⟨leftExponent,
      ⟨inLeft, le_trans
        (le_add_of_nonneg_right (zero_le : (0 : ℚ≥0) ≤ rightExponent)) membership.2⟩,
      rightExponent,
      ⟨inRight, le_trans
        (le_add_of_nonneg_left (zero_le : (0 : ℚ≥0) ≤ leftExponent)) membership.2⟩,
      rfl⟩
  one_mem' := by
    intro cutoff
    exact (Set.finite_singleton (0 : ℚ≥0)).subset fun exponent membership =>
      HahnSeries.support_single_subset membership.1
  neg_mem' := by
    intro series seriesFinite cutoff
    exact (seriesFinite cutoff).subset fun exponent membership =>
      ⟨HahnSeries.support_neg_subset series membership.1, membership.2⟩

namespace RationalExponentSeries

/-- The monomial of exponent one has finite support in every bounded interval. -/
theorem t_mem (κ : Type u) [CommRing κ] :
    HahnSeries.single (1 : ℚ≥0) 1 ∈ RationalExponentSeries κ := by
  intro cutoff
  exact (Set.finite_singleton (1 : ℚ≥0)).subset fun exponent membership =>
    HahnSeries.support_single_subset membership.1

/-- The monomial `t` of exponent `1`. -/
def t (κ : Type u) [CommRing κ] : RationalExponentSeries κ :=
  ⟨HahnSeries.single (1 : ℚ≥0) 1, t_mem κ⟩

/-- The `t`-adic topology on the rational-exponent series ring. -/
instance instTopologicalSpace (κ : Type u) [CommRing κ] :
    TopologicalSpace (RationalExponentSeries κ) :=
  (Ideal.span {t κ}).adicTopology

/-- The rational-exponent series ring over a field is a domain. -/
instance instIsDomain (κ : Type u) [Field κ] : IsDomain (RationalExponentSeries κ) :=
  inferInstance

end RationalExponentSeries
