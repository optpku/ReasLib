/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Set
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sufficient decrease for extended-real objectives

Sufficient decrease means every successor objective value is finite and
each objective drop dominates a fixed positive multiple of the squared
step norm. On the finite part of a bounded-below energy sequence this
implies that successive step distances tend to zero.

If the real sublevel sets are bounded, a finite first successor objective
value and nonnegative dissipation at each step give a bounded trajectory.
Both results allow an infinite initial objective value.
-/

public section

universe u

namespace Function

variable {E : Type u} [NormedAddCommGroup E]

/-- An objective `Ψ` has sufficient decrease along `z` if every successor objective value
is finite and one positive coefficient times the squared step norm is bounded by the
objective drop at every step. -/
@[expose]
def HasSufficientDecrease (Ψ : E → WithTop ℝ) (z : ℕ → E) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℕ,
    Ψ (z (k + 1)) < ⊤ ∧
      Ψ (z (k + 1)) + WithTop.some (ρ * ‖z (k + 1) - z k‖ ^ 2) ≤ Ψ (z k)

/-- When `values` gives real representatives of the objective at every index of `z`,
sufficient decrease is equivalent to a uniform positive coefficient times the squared step
norm being bounded by the difference of successive real objective values. -/
theorem hasSufficientDecrease_iff_sub (Ψ : E → WithTop ℝ) (z : ℕ → E)
    (values : ℕ → ℝ) (hValues : ∀ k, Ψ (z k) = (values k : WithTop ℝ)) :
    HasSufficientDecrease Ψ z ↔
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℕ, ρ * ‖z (k + 1) - z k‖ ^ 2 ≤ values k - values (k + 1) := by
  -- Keep the same positive coefficient for all steps and compare the bounds pointwise.
  unfold HasSufficientDecrease
  -- Both values are finite, so the sum and the objective drop can be compared in ℝ.
  simp only [hValues, WithTop.coe_lt_top, true_and,
    ← WithTop.coe_add, WithTop.coe_le_coe, le_sub_iff_add_le']

end Function

open Filter Set
open scoped Topology

/-- If a bounded-below extended-real energy is finite at every successor and each
energy drop controls the squared step distance with a fixed positive coefficient,
then successive distances tend to zero. The initial energy may be infinite. -/
theorem Function.tendsto_dist_succ_of_sufficient_decrease {X : Type*} [PseudoMetricSpace X]
    (z : ℕ → X) (energy : ℕ → WithTop ℝ) (hBelow : BddBelow (range energy))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hStep : ∀ k : ℕ, energy (k + 1) < ⊤ ∧
      energy (k + 1) + (↑(ρ * dist (z (k + 1)) (z k) ^ 2) : WithTop ℝ) ≤ energy k) :
    Tendsto (fun k ↦ dist (z (k + 1)) (z k)) atTop (𝓝 0) := by
  -- Only the successor tail is known to have finite energies.
  let u : ℕ → X := fun k ↦ z (k + 1)
  let values : ℕ → ℝ := fun k ↦ (energy (k + 1)).untop (hStep k).1.ne
  have hValues (k : ℕ) : energy (k + 1) = (values k : WithTop ℝ) :=
    (WithTop.coe_untop _ _).symm
  -- A lower bound is finite since it lies below the first finite value of the tail.
  obtain ⟨b, hb⟩ := hBelow
  have hbFinite : b ≠ ⊤ := ((hb (mem_range_self 1)).trans_lt (hStep 0).1).ne
  obtain ⟨bReal, rfl⟩ := WithTop.ne_top_iff_exists.mp hbFinite
  have hValuesBelow : BddBelow (range values) := by
    refine ⟨bReal, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact WithTop.coe_le_coe.mp ((hb (mem_range_self (k + 1))).trans_eq (hValues k))
  have hDrop (k : ℕ) : ρ * dist (u (k + 1)) (u k) ^ 2 ≤ values k - values (k + 1) := by
    have h := (hStep (k + 1)).2
    rw [hValues (k + 1), hValues k, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    exact le_sub_iff_add_le'.mpr h
  -- The decreasing real energy converges, so its successive drops tend to zero.
  have hAnti : Antitone values := antitone_nat_of_succ_le fun k ↦
    sub_nonneg.mp ((mul_nonneg hρ.le (sq_nonneg _)).trans (hDrop k))
  have hEnergy := tendsto_atTop_ciInf hAnti hValuesBelow
  have hSucc := (tendsto_add_atTop_iff_nat 1).mpr hEnergy
  have hQuot : Tendsto (fun k ↦ (values k - values (k + 1)) / ρ) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (hEnergy.sub hSucc).div_const ρ
  have hSqrt : Tendsto (fun k ↦ Real.sqrt ((values k - values (k + 1)) / ρ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hQuot.sqrt
  -- Squeeze the shifted distances and then remove the shift.
  refine (tendsto_add_atTop_iff_nat 1).mp (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hSqrt)
  intro k
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hρ, mul_comm]
  exact hDrop k

/-- The objective values along a sequence are antitone if every objective drop
dominates a nonnegative dissipation term. -/
private lemma Function.antitone_objective_of_nonneg_dissipation {X : Type*}
    {Ψ : X → WithTop ℝ} {z : ℕ → X} {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k)
    (hStep : ∀ k, Ψ (z (k + 1)) + (D k : WithTop ℝ) ≤ Ψ (z k)) :
    Antitone (Ψ ∘ z) := by
  refine antitone_nat_of_succ_le ?_
  intro k
  have hPenalty : (0 : WithTop ℝ) ≤ (D k : WithTop ℝ) := WithTop.coe_nonneg.mpr (hD k)
  exact (le_add_of_nonneg_right hPenalty).trans (hStep k)

/-- A sequence has bounded range if the objective has bounded real sublevel sets,
is finite at `z 1`, and decreases along each step by at least a nonnegative
dissipation term. The objective at `z 0` may be infinite. -/
theorem Function.isBounded_range_of_bounded_sublevels_of_descent {X : Type*} [Bornology X]
    (Ψ : X → WithTop ℝ) (z : ℕ → X) (D : ℕ → ℝ)
    (hSublevels : ∀ a : ℝ, Bornology.IsBounded {x | Ψ x ≤ (a : WithTop ℝ)})
    (hFinite : Ψ (z 1) < ⊤) (hD : ∀ k, 0 ≤ D k)
    (hStep : ∀ k, Ψ (z (k + 1)) + (D k : WithTop ℝ) ≤ Ψ (z k)) :
    Bornology.IsBounded (Set.range z) := by
  have hAntitone := Function.antitone_objective_of_nonneg_dissipation hD hStep
  -- The finite objective at the first successor bounds the entire tail in one sublevel.
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hFinite.ne
  have hTail : Bornology.IsBounded (Set.range (z ∘ Nat.succ)) := by
    refine (hSublevels a).subset ?_
    rw [Set.range_subset_iff]
    intro k
    calc
      Ψ (z k.succ) ≤ Ψ (z 1) := hAntitone (Nat.succ_le_succ (Nat.zero_le k))
      _ = (a : WithTop ℝ) := ha.symm
  -- The initial point is the only point outside the successor range that must be added.
  rw [← Nat.range_of_succ z]
  exact Bornology.isBounded_singleton.union hTail
