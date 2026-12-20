/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Perturbation
public import ReasLib.Analysis.Convex.Sublinear
public import ReasLib.Optimization.IntegerProgramming.CommonDenominator
import ReasLib.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational-ray tests and consequences of minimal validity for the continuous infinite relaxation. -/

public section

open Set
open scoped IntegerVectorNotation

variable {q : ℕ}

/-- A minimal valid function for the continuous infinite relaxation vanishes at the origin. -/
lemma IsMinimalValidFunctionForContinuousInfiniteRelaxation.map_zero
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    ψ 0 = 0 := by
  -- Minimality forbids lowering the origin value to `0`.
  have hreset :
      IsValidFunctionForContinuousInfiniteRelaxation f (fun r ↦ if r = 0 then 0 else ψ r) :=
    IsValidFunctionForContinuousInfiniteRelaxation.reset_zero hψ.toIsValidFunctionForContinuousInfiniteRelaxation
  have hzero_nonneg : 0 ≤ ψ 0 := by
    -- Add arbitrarily much mass at the origin; validity then forces `ψ 0` to be nonnegative.
    by_contra hneg
    have hneg' : ψ 0 < 0 := lt_of_not_ge hneg
    obtain ⟨M, hM⟩ :=
      exists_nat_cutViolation_of_negativeSlope
        (a := ψ (-f)) (b := ψ 0) (D := 1) hneg' Nat.succ_pos'
    have hy :
        Finsupp.single (-f) (1 : NNReal) + Finsupp.single 0 (M : NNReal) ∈
          continuous_infinite_relaxation_feasible_set f := by
      rw [mem_continuous_infinite_relaxation_feasible_set_iff]
      refine (mem_integerVectors_iff).2 ?_
      refine ⟨0, ?_⟩
      ext i
      rw [continuous_infinite_balance_apply, Finsupp.sum_add_index]
      · simp
      · simp
      · intro s a b₁ b₂
        simp [NNReal.coe_add, add_mul]
    have hvalid :
        1 ≤
          (Finsupp.single (-f) (1 : NNReal) + Finsupp.single 0 (M : NNReal)).sum
            (fun s a ↦ ψ s * (a : ℝ)) := by
      exact continuous_infinite_valid_function_one_le
        hψ.toIsValidFunctionForContinuousInfiniteRelaxation hy
    have hsum :
        (Finsupp.single (-f) (1 : NNReal) + Finsupp.single 0 (M : NNReal)).sum
          (fun s a ↦ ψ s * (a : ℝ)) =
            ψ (-f) + ψ 0 * (M : ℝ) := by
      rw [Finsupp.sum_add_index]
      · simp
      · simp
      · intro s a b₁ b₂
        simp [NNReal.coe_add, left_distrib]
    rw [hsum] at hvalid
    have hvalid' : 1 ≤ ψ (-f) + ψ 0 * ((M * 1 : ℕ) : ℝ) := by
      simpa using hvalid
    linarith
  have hle : ∀ r : Fin q → ℝ, (if r = 0 then 0 else ψ r) ≤ ψ r := by
    intro r
    by_cases hr : r = 0
    · simpa [hr] using hzero_nonneg
    · simp [hr]
  have heq :=
    continuous_infinite_minimal_valid_function_eq_of_le hψ hreset hle
  have hpoint := congrArg (fun ρ : (Fin q → ℝ) → ℝ ↦ ρ 0) heq
  simpa using hpoint.symm

/-- Every minimal valid function for the continuous infinite relaxation is subadditive. -/
lemma IsMinimalValidFunctionForContinuousInfiniteRelaxation.subadditive
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    ψ.Subadditive := by
  intro r₁ r₂
  by_contra hlt
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ r
  have hρvalid :
      IsValidFunctionForContinuousInfiniteRelaxation f ρ := by
    simpa [ρ] using
      IsValidFunctionForContinuousInfiniteRelaxation.replace_at_add
        hψ.toIsValidFunctionForContinuousInfiniteRelaxation r₁ r₂
  have hle : ∀ r : Fin q → ℝ, ρ r ≤ ψ r := by
    intro r
    by_cases hr : r = r₁ + r₂
    · have hlt' : ψ r₁ + ψ r₂ < ψ (r₁ + r₂) := lt_of_not_ge hlt
      exact le_of_lt <| by simpa [ρ, hr] using hlt'
    · simp [ρ, hr]
  have heq :=
    continuous_infinite_minimal_valid_function_eq_of_le hψ hρvalid hle
  have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ (r₁ + r₂)) heq
  have hcontr : ψ r₁ + ψ r₂ = ψ (r₁ + r₂) := by
    simpa [ρ] using hpoint
  linarith

/-- Every minimal valid function for the continuous infinite relaxation is positively homogeneous. -/
lemma IsMinimalValidFunctionForContinuousInfiniteRelaxation.positivelyHomogeneous
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    ψ.PositivelyHomogeneous := by
  intro r c hc
  by_cases hr : r = 0
  · -- The origin case reduces to the already established value `ψ 0 = 0`.
    simp [hr, IsMinimalValidFunctionForContinuousInfiniteRelaxation.map_zero hψ]
  by_cases hc1 : c = 1
  · simp [hc1]
  have hfix : c • r ≠ r := by
    intro hfix
    apply hr
    ext i
    have hi := congrArg (fun u : Fin q → ℝ ↦ u i) hfix
    have hi' : c * r i = r i := by
      simpa [Pi.smul_apply, smul_eq_mul] using hi
    have hmul : (c - 1) * r i = 0 := by
      calc
        (c - 1) * r i = c * r i - r i := by ring
        _ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc1)
  let t : Fin q → ℝ := c • r
  let ρ₁ : (Fin q → ℝ) → ℝ := fun s ↦ if s = r then c⁻¹ * ψ t else ψ s
  have hρ₁valid :
      IsValidFunctionForContinuousInfiniteRelaxation f ρ₁ := by
    -- Replace the value at `r` using the value at `t`.
    simpa [ρ₁, t] using
      IsValidFunctionForContinuousInfiniteRelaxation.replace_at_smul
        hψ.toIsValidFunctionForContinuousInfiniteRelaxation (r := r) (c := c) hc hfix
  have hfirst : ψ r ≤ c⁻¹ * ψ t := by
    by_contra hlt
    have hle : ∀ s : Fin q → ℝ, ρ₁ s ≤ ψ s := by
      intro s
      by_cases hs : s = r
      · have hstrict : c⁻¹ * ψ t < ψ r := lt_of_not_ge hlt
        simpa [ρ₁, hs] using le_of_lt hstrict
      · simp [ρ₁, hs]
    have heq :=
      continuous_infinite_minimal_valid_function_eq_of_le hψ hρ₁valid hle
    have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ r) heq
    have hcontr : c⁻¹ * ψ t = ψ r := by
      simpa [ρ₁] using hpoint
    exact (lt_of_not_ge hlt).ne hcontr
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hfixInv : c⁻¹ • t ≠ t := by
    intro h
    have hr_eq_t : r = t := by
      calc
        r = c⁻¹ • t := by
          simp [t, smul_smul, inv_mul_cancel₀ (ne_of_gt hc)]
        _ = t := h
    exact hfix hr_eq_t.symm
  let ρ₂ : (Fin q → ℝ) → ℝ := fun s ↦ if s = t then c * ψ r else ψ s
  have hρ₂valid :
      IsValidFunctionForContinuousInfiniteRelaxation f ρ₂ := by
    -- Apply the same perturbation at `t = c • r` with scalar `c⁻¹`.
    have hscaleInv : c⁻¹ • t = r := by
      simp [t, smul_smul, inv_mul_cancel₀ (ne_of_gt hc)]
    simpa [ρ₂, t, inv_inv, hscaleInv] using
      IsValidFunctionForContinuousInfiniteRelaxation.replace_at_smul
        hψ.toIsValidFunctionForContinuousInfiniteRelaxation (r := t) (c := c⁻¹) hcinv hfixInv
  have hsecond : ψ t ≤ c * ψ r := by
    by_contra hlt
    have hle : ∀ s : Fin q → ℝ, ρ₂ s ≤ ψ s := by
      intro s
      by_cases hs : s = t
      · have hstrict : c * ψ r < ψ t := lt_of_not_ge hlt
        simpa [ρ₂, hs] using le_of_lt hstrict
      · simp [ρ₂, hs]
    have heq :=
      continuous_infinite_minimal_valid_function_eq_of_le hψ hρ₂valid hle
    have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ t) heq
    have hcontr : c * ψ r = ψ t := by
      simpa [ρ₂] using hpoint
    exact (lt_of_not_ge hlt).ne hcontr
  have hfirst' : c * ψ r ≤ ψ t := by
    -- Multiply the first inequality by the positive scalar `c`.
    calc
      c * ψ r ≤ c * (c⁻¹ * ψ t) :=
        mul_le_mul_of_nonneg_left hfirst (le_of_lt hc)
      _ = ψ t := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
  simpa [t, mul_comm] using le_antisymm hsecond hfirst'

/-- A minimal valid function for the continuous infinite relaxation is sublinear. -/
theorem IsMinimalValidFunctionForContinuousInfiniteRelaxation.sublinear
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) :
    ψ.Sublinear := by
  refine ⟨?_, ?_⟩
  · exact IsMinimalValidFunctionForContinuousInfiniteRelaxation.subadditive hψ
  · exact IsMinimalValidFunctionForContinuousInfiniteRelaxation.positivelyHomogeneous hψ

/-- The assignment with one unit at `-f` and a natural multiple of the common denominator at the
rational direction `r` is feasible for the continuous infinite relaxation at shift `f`. -/
lemma continuous_rational_slice_feasible
    (f : Fin q → ℝ) (r : Fin q → ℚ) (M : ℕ) :
    Finsupp.single (-f) (1 : NNReal) +
        Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r : NNReal) ∈
      continuous_infinite_relaxation_feasible_set f := by
  rw [mem_continuous_infinite_relaxation_feasible_set_iff]
  refine (mem_integerVectors_iff).2 ?_
  refine ⟨fun i ↦ (M : ℤ) * common_denominator_scaled_vector r i, ?_⟩
  have hbase :
      (Finsupp.single (-f) (1 : NNReal)).sum (fun s a ↦ (a : ℝ) • s) = -f := by
    -- The base singleton contributes exactly one copy of `-f`.
    rw [Finsupp.sum_single_index]
    · ext i
      simp
    · ext i
      simp
  have hdir :
      (Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r : NNReal)).sum
        (fun s a ↦ (a : ℝ) • s) =
        (((M * rational_vector_common_denominator r : ℕ) : ℝ)) •
          (fun i ↦ (r i : ℝ)) := by
    -- The directional singleton contributes the expected scalar multiple of the rational slice.
    rw [Finsupp.sum_single_index]
    · ext i
      simp [Pi.smul_apply, smul_eq_mul]
    · ext i
      simp
  have hscaled :
      (((M * rational_vector_common_denominator r : ℕ) : ℝ)) •
          (fun i ↦ (r i : ℝ)) =
        fun i ↦ (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
    -- Express the scaled rational direction as an embedded integer vector.
    ext i
    have hi :
        ((common_denominator_scaled_vector r i : ℤ) : ℝ) =
          (rational_vector_common_denominator r : ℝ) * (r i : ℝ) := by
      simpa [Pi.smul_apply, smul_eq_mul] using
        congrFun (common_denominator_scaled_vector_eq_smul_real r) i
    calc
      ((((M * rational_vector_common_denominator r : ℕ) : ℝ)) • (fun i ↦ (r i : ℝ))) i =
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) * (r i : ℝ) := by
            simp [Pi.smul_apply, smul_eq_mul]
      _ = (M : ℝ) * ((rational_vector_common_denominator r : ℝ) * (r i : ℝ)) := by
            simp [Nat.cast_mul, mul_assoc]
      _ = (M : ℝ) * ((common_denominator_scaled_vector r i : ℤ) : ℝ) := by
            rw [hi.symm]
      _ = (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
            simp
  ext i
  have hsum :
      (Finsupp.single (-f) (1 : NNReal) +
          Finsupp.single (fun j ↦ (r j : ℝ))
            (M * rational_vector_common_denominator r : NNReal)).sum
        (fun s a ↦ (a : ℝ) • s) =
        -f +
          fun j ↦ (((M : ℤ) * common_denominator_scaled_vector r j : ℤ) : ℝ) := by
    calc
      (Finsupp.single (-f) (1 : NNReal) +
            Finsupp.single (fun j ↦ (r j : ℝ))
              (M * rational_vector_common_denominator r : NNReal)).sum
          (fun s a ↦ (a : ℝ) • s) =
          (Finsupp.single (-f) (1 : NNReal)).sum (fun s a ↦ (a : ℝ) • s) +
            (Finsupp.single (fun j ↦ (r j : ℝ))
              (M * rational_vector_common_denominator r : NNReal)).sum
              (fun s a ↦ (a : ℝ) • s) := by
            rw [Finsupp.sum_add_index]
            · intro a ha
              simp
            · intro a ha b₁ b₂
              simp [NNReal.coe_add, add_smul]
      _ = -f + ((((M * rational_vector_common_denominator r : ℕ) : ℝ)) •
            (fun j ↦ (r j : ℝ))) := by
            rw [hbase, hdir]
      _ = -f + fun j ↦ (((M : ℤ) * common_denominator_scaled_vector r j : ℤ) : ℝ) := by
            rw [hscaled]
  have hi :
      ((Finsupp.single (-f) (1 : NNReal) +
            Finsupp.single (fun j ↦ (r j : ℝ))
              (M * rational_vector_common_denominator r : NNReal)).sum
          (fun s a ↦ (a : ℝ) • s)) i =
        -f i + (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
    simpa [Pi.add_apply] using congrArg (fun u : Fin q → ℝ ↦ u i) hsum
  calc
    continuous_infinite_balance f
        (Finsupp.single (-f) (1 : NNReal) +
          Finsupp.single (fun j ↦ (r j : ℝ))
            (M * rational_vector_common_denominator r : NNReal)) i =
        (f +
          (Finsupp.single (-f) (1 : NNReal) +
            Finsupp.single (fun j ↦ (r j : ℝ))
              (M * rational_vector_common_denominator r : NNReal)).sum
            (fun s a ↦ (a : ℝ) • s)) i := by
          rw [continuous_infinite_balance]
    _ = f i + (-f i + (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ)) := by
          rw [Pi.add_apply, hi]
    _ = (((M : ℤ) * common_denominator_scaled_vector r i : ℤ) : ℝ) := by
          ring

/-- The cut value of the denominator-cleared rational assignment is the base value `ψ (-f)` plus
the value in direction `r` scaled by `M` times the common denominator. -/
lemma continuous_rational_slice_cut_value
    (f : Fin q → ℝ) (ψ : (Fin q → ℝ) → ℝ) (r : Fin q → ℚ) (M : ℕ) :
    (Finsupp.single (-f) (1 : NNReal) +
        Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r : NNReal)).sum
      (fun s a ↦ ψ s * (a : ℝ)) =
      ψ (-f) +
        ψ (fun i ↦ (r i : ℝ)) *
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
  have hbase :
      (Finsupp.single (-f) (1 : NNReal)).sum (fun s a ↦ ψ s * (a : ℝ)) = ψ (-f) := by
    -- The base singleton contributes a single copy of `ψ (-f)`.
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  have hdir :
      (Finsupp.single (fun i ↦ (r i : ℝ))
          (M * rational_vector_common_denominator r : NNReal)).sum
        (fun s a ↦ ψ s * (a : ℝ)) =
        ψ (fun i ↦ (r i : ℝ)) *
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
    -- The directional singleton contributes the slope times the chosen step size.
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  calc
    (Finsupp.single (-f) (1 : NNReal) +
          Finsupp.single (fun i ↦ (r i : ℝ))
            (M * rational_vector_common_denominator r : NNReal)).sum
        (fun s a ↦ ψ s * (a : ℝ)) =
        (Finsupp.single (-f) (1 : NNReal)).sum (fun s a ↦ ψ s * (a : ℝ)) +
          (Finsupp.single (fun i ↦ (r i : ℝ))
            (M * rational_vector_common_denominator r : NNReal)).sum
            (fun s a ↦ ψ s * (a : ℝ)) := by
          rw [Finsupp.sum_add_index]
          · simp
          · simp [NNReal.coe_add, left_distrib]
    _ = ψ (-f) + ψ (fun i ↦ (r i : ℝ)) *
          (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
          rw [hbase, hdir]

/-- Every valid function for the continuous infinite relaxation is nonnegative on rational
vectors. -/
lemma continuousInfiniteValidFunctionNonnegOnRationalVectors
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (r : Fin q → ℚ) :
    0 ≤ ψ (fun i ↦ (r i : ℝ)) := by
  by_contra hnonneg
  have hneg : ψ (fun i ↦ (r i : ℝ)) < 0 := lt_of_not_ge hnonneg
  have hDpos : 0 < rational_vector_common_denominator r := by
    exact Nat.pos_of_ne_zero (rational_vector_common_denominator_ne_zero r)
  obtain ⟨M, hM⟩ :=
    exists_nat_cutViolation_of_negativeSlope
      (a := ψ (-f))
      (b := ψ (fun i ↦ (r i : ℝ)))
      (D := rational_vector_common_denominator r)
      hneg hDpos
  have hvalidM :
      1 ≤
        (Finsupp.single (-f) (1 : NNReal) +
            Finsupp.single (fun i ↦ (r i : ℝ))
              (M * rational_vector_common_denominator r : NNReal)).sum
          (fun s a ↦ ψ s * (a : ℝ)) := by
    exact continuous_infinite_valid_function_one_le hψ
      (continuous_rational_slice_feasible (f := f) (r := r) (M := M))
  rw [continuous_rational_slice_cut_value
    (f := f) (ψ := ψ) (r := r) (M := M)] at hvalidM
  have hvalidM' :
      1 ≤
        ψ (-f) +
          ψ (fun i ↦ (r i : ℝ)) *
            (((M * rational_vector_common_denominator r : ℕ) : ℝ)) := by
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hvalidM
  nlinarith

/-- Every minimal valid function for the continuous infinite relaxation is pointwise nonnegative. -/
theorem IsMinimalValidFunctionForContinuousInfiniteRelaxation.nonnegative
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ) (r : Fin q → ℝ) :
    0 ≤ ψ r := by
  -- Sublinearity gives continuity in finite dimension.
  have hsublinear : ψ.Sublinear :=
    IsMinimalValidFunctionForContinuousInfiniteRelaxation.sublinear hψ
  have hcont : Continuous ψ :=
    Function.Sublinear.continuous hsublinear
  let φ : (Fin q → ℚ) → Fin q → ℝ := fun s i ↦ (s i : ℝ)
  have hDense : DenseRange φ := DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hClosed : IsClosed {s : Fin q → ℝ | 0 ≤ ψ s} := by
    change IsClosed (ψ ⁻¹' Set.Ici (0 : ℝ))
    exact isClosed_Ici.preimage hcont
  have hSubset : Set.range φ ⊆ {s : Fin q → ℝ | 0 ≤ ψ s} := by
    rintro _ ⟨s, rfl⟩
    exact continuousInfiniteValidFunctionNonnegOnRationalVectors
      hψ.toIsValidFunctionForContinuousInfiniteRelaxation s
  have hClosureSubset : closure (Set.range φ) ⊆ {s : Fin q → ℝ | 0 ≤ ψ s} :=
    closure_minimal hSubset hClosed
  have hr_closure : r ∈ closure (Set.range φ) := by
    simp [hDense.closure_range]
  exact hClosureSubset hr_closure

/-- A minimal valid coefficient function for the continuous infinite relaxation is sublinear. -/
instance instIsMinimalValidFunctionForContinuousInfiniteRelaxationToSublinear
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    [hψ : IsMinimalValidFunctionForContinuousInfiniteRelaxation f ψ] :
    ψ.Sublinear :=
  IsMinimalValidFunctionForContinuousInfiniteRelaxation.sublinear hψ
