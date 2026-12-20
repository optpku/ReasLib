/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixedInfiniteRelaxation
public import ReasLib.Analysis.Convex.Sublinear
import ReasLib.Analysis.Convex.Sublinear.Finsupp
import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Minimality
import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation.Perturbation
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coefficient replacements and minimality laws for the mixed infinite relaxation. -/

public section

variable {q : ℕ}

namespace IsValidGomoryJohnsonPair

/-- Resetting only `ψ 0` to zero preserves validity of a mixed Gomory–Johnson pair.
The origin contributes nothing to the balance vector. -/
theorem reset_psi_zero
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ) :
    IsValidGomoryJohnsonPair f π (fun r ↦ if r = 0 then 0 else ψ r) := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = 0 then 0 else ψ r
  refine
    { nonneg := hπψ.nonneg
      one_le := ?_ }
  intro x y hxy
  let y' : (Fin q → ℝ) →₀ NNReal := y.erase 0
  have hvec_zero (s : Fin q → ℝ) : ((0 : NNReal) : ℝ) • s = 0 := by
    simp
  have hψ_zero (s : Fin q → ℝ) : ψ s * ((0 : NNReal) : ℝ) = 0 := by
    simp
  have hρ_zero (s : Fin q → ℝ) : ρ s * ((0 : NNReal) : ℝ) = 0 := by
    simp [ρ]
  have hxy_balance : (x, y') ∈ mixed_integer_relaxation_set f := by
    -- Erasing the origin from the continuous part keeps the mixed balance unchanged.
    rw [mem_mixed_integer_relaxation_set_iff] at hxy ⊢
    rcases hxy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hy_sum :
        y'.sum (fun r a ↦ (a : ℝ) • r) = y.sum (fun r a ↦ (a : ℝ) • r) := by
      have hsum :
          y.sum (fun r a ↦ (a : ℝ) • r) =
            y'.sum (fun r a ↦ (a : ℝ) • r) + (y 0 : ℝ) • (0 : Fin q → ℝ) := by
        simpa [y', add_comm, add_left_comm, add_assoc] using
          (Finsupp.add_sum_erase' y 0 (fun r a ↦ (a : ℝ) • r) hvec_zero).symm
      simpa using hsum.symm
    calc
      f + x.sum (fun r n ↦ (n : ℝ) • r) + y'.sum (fun r a ↦ (a : ℝ) • r) =
          f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r a ↦ (a : ℝ) • r) := by
            rw [hy_sum]
      _ = fun i ↦ (z i : ℝ) := hz
  have hcut_eq :
      x.sum (fun r n ↦ π r * (n : ℝ)) + y.sum (fun r a ↦ ρ r * (a : ℝ)) =
        x.sum (fun r n ↦ π r * (n : ℝ)) + y'.sum (fun r a ↦ ψ r * (a : ℝ)) := by
    have hy_erase :
        (y.erase 0).sum (fun r a ↦ ρ r * (a : ℝ)) =
          (y.erase 0).sum (fun r a ↦ ψ r * (a : ℝ)) := by
      refine continuousAssignmentSumEqOfEqOnSupport (y := y.erase 0) (ρ := ρ) (ψ := ψ) ?_
      intro s hs
      have hs_ne : s ≠ 0 := by
        intro hs_eq
        subst hs_eq
        simp at hs
      simp [ρ, hs_ne]
    have hy_sum :
        y.sum (fun r a ↦ ρ r * (a : ℝ)) =
          y'.sum (fun r a ↦ ψ r * (a : ℝ)) := by
      calc
        y.sum (fun r a ↦ ρ r * (a : ℝ)) =
            (y.erase 0).sum (fun r a ↦ ρ r * (a : ℝ)) + ρ 0 * (y 0 : ℝ) := by
              simpa [y', add_comm, add_left_comm, add_assoc] using
                (Finsupp.add_sum_erase' y 0 (fun r a ↦ ρ r * (a : ℝ)) hρ_zero).symm
        _ = (y.erase 0).sum (fun r a ↦ ψ r * (a : ℝ)) := by
              simpa [ρ] using hy_erase
        _ = y'.sum (fun r a ↦ ψ r * (a : ℝ)) := by
              rfl
    rw [hy_sum]
  calc
    1 ≤ x.sum (fun r n ↦ π r * (n : ℝ)) + y'.sum (fun r a ↦ ψ r * (a : ℝ)) :=
      hπψ.one_le hxy_balance
    _ = x.sum (fun r n ↦ π r * (n : ℝ)) + y.sum (fun r a ↦ ρ r * (a : ℝ)) := by
      rw [hcut_eq]

/-- Replacing only `ψ (r₁ + r₂)` by `ψ r₁ + ψ r₂` preserves validity of a mixed
Gomory–Johnson pair. -/
theorem replace_psi_at_add
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    (r₁ r₂ : Fin q → ℝ) :
    IsValidGomoryJohnsonPair f π (fun r ↦ if r = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ r) := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ r
  refine
    { nonneg := hπψ.nonneg
      one_le := ?_ }
  intro x y hxy
  let g : Fin q → ℝ := f + x.sum (fun r n ↦ (n : ℝ) • r)
  let a : NNReal := y (r₁ + r₂)
  let y' : (Fin q → ℝ) →₀ NNReal :=
    y.erase (r₁ + r₂) + Finsupp.single r₁ a + Finsupp.single r₂ a
  have hy_feasible : IsContinuousInfiniteRelaxationFeasible g y := by
    refine ⟨?_⟩
    simpa [g, mixed_integer_relaxation_set, continuous_infinite_balance, add_assoc, add_left_comm]
      using hxy
  have hy'_balance :
      continuous_infinite_balance g y' = continuous_infinite_balance g y := by
    -- Freeze the integer part inside the shift vector `g`.
    simpa [g, y', a] using
      continuousInfiniteSplitBalance (f := g) (x := y) (r₁ := r₁) (r₂ := r₂)
  have hxy' : (x, y') ∈ mixed_integer_relaxation_set f := by
    rw [mem_mixed_integer_relaxation_set_iff]
    rcases mem_integerVectors_iff.mp hy_feasible.balance_mem_integerVectors with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    calc
      f + x.sum (fun r n ↦ (n : ℝ) • r) + y'.sum (fun r b ↦ (b : ℝ) • r) =
          continuous_infinite_balance g y' := by
            simp [g, continuous_infinite_balance, add_assoc]
      _ = continuous_infinite_balance g y := hy'_balance
      _ = f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r b ↦ (b : ℝ) • r) := by
            simp [g, continuous_infinite_balance, add_assoc]
      _ = fun i ↦ (z i : ℝ) := by
            simpa [Function.comp_def, g, continuous_infinite_balance, add_assoc] using hz
  have hsum_support :
      y.sum (fun s b ↦ ρ s * (b : ℝ)) =
        y.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (ψ r₁ + ψ r₂ - ψ (r₁ + r₂)) := by
    -- Isolate the changed coefficient before comparing `ρ` and `ψ`.
    have hρ_zero (s : Fin q → ℝ) : ρ s * ((0 : NNReal) : ℝ) = 0 := by
      simp [ρ]
    have hψ_zero (s : Fin q → ℝ) : ψ s * ((0 : NNReal) : ℝ) = 0 := by
      simp
    rw [← Finsupp.add_sum_erase' y (r₁ + r₂) (fun s b ↦ ρ s * (b : ℝ)) hρ_zero]
    rw [← Finsupp.add_sum_erase' y (r₁ + r₂) (fun s b ↦ ψ s * (b : ℝ)) hψ_zero]
    have herase_eq :
        (y.erase (r₁ + r₂)).sum (fun s b ↦ ρ s * (b : ℝ)) =
          (y.erase (r₁ + r₂)).sum (fun s b ↦ ψ s * (b : ℝ)) := by
      refine continuousAssignmentSumEqOfEqOnSupport (y := y.erase (r₁ + r₂)) (ρ := ρ) (ψ := ψ) ?_
      intro s hs
      have hs_ne : s ≠ r₁ + r₂ := by
        intro hs_eq
        subst hs_eq
        simp at hs
      simp [ρ, hs_ne]
    rw [herase_eq]
    simp [ρ, a]
    ring
  have hy_sum :
      y'.sum (fun s b ↦ ψ s * (b : ℝ)) =
        y.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (ψ r₁ + ψ r₂ - ψ (r₁ + r₂)) := by
    -- The split weighted-sum bridge gives the same correction term.
    simpa [y', a, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      continuousInfiniteSplitWeightedSum (ρ := ψ) (x := y) (r₁ := r₁) (r₂ := r₂)
  calc
    1 ≤ x.sum (fun r n ↦ π r * (n : ℝ)) + y'.sum (fun r b ↦ ψ r * (b : ℝ)) :=
      hπψ.one_le hxy'
    _ = x.sum (fun r n ↦ π r * (n : ℝ)) + y.sum (fun r b ↦ ρ r * (b : ℝ)) := by
      rw [hy_sum, hsum_support]

/-- If `0 < c` and `c • r ≠ r`, replacing only `ψ r` by `c⁻¹ * ψ (c • r)` preserves
validity of a mixed Gomory–Johnson pair. -/
theorem replace_psi_at_smul
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ} {r : Fin q → ℝ} {c : ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    (hc : 0 < c) (hfix : c • r ≠ r) :
    IsValidGomoryJohnsonPair f π (fun s ↦ if s = r then c⁻¹ * ψ (c • r) else ψ s) := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun s ↦ if s = r then c⁻¹ * ψ (c • r) else ψ s
  refine
    { nonneg := hπψ.nonneg
      one_le := ?_ }
  intro x y hxy
  let g : Fin q → ℝ := f + x.sum (fun s n ↦ (n : ℝ) • s)
  let a : NNReal := y r
  let cInv : NNReal := ⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩
  let y' : (Fin q → ℝ) →₀ NNReal := y.erase r + Finsupp.single (c • r) (cInv * a)
  have hy_feasible : IsContinuousInfiniteRelaxationFeasible g y := by
    refine ⟨?_⟩
    simpa [g, mixed_integer_relaxation_set, continuous_infinite_balance, add_assoc, add_left_comm]
      using hxy
  have hy'_balance :
      continuous_infinite_balance g y' =
        continuous_infinite_balance g y + (a : ℝ) • (c⁻¹ • (c • r) - r) := by
    -- Freeze the integer part inside the shift vector `g`.
    simpa [g, y', a, cInv] using
      continuousInfiniteScaledTransferBalance (f := g) (x := y) (r := r) (c := c) hc hfix
  have hscale : c⁻¹ • (c • r) = r := by
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  have hxy' : (x, y') ∈ mixed_integer_relaxation_set f := by
    rw [mem_mixed_integer_relaxation_set_iff]
    rcases mem_integerVectors_iff.mp hy_feasible.balance_mem_integerVectors with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    calc
      f + x.sum (fun s n ↦ (n : ℝ) • s) + y'.sum (fun s b ↦ (b : ℝ) • s) =
          continuous_infinite_balance g y' := by
            simp [g, continuous_infinite_balance, add_assoc]
      _ = continuous_infinite_balance g y := by
            simp [hy'_balance, hscale]
      _ = f + x.sum (fun s n ↦ (n : ℝ) • s) + y.sum (fun s b ↦ (b : ℝ) • s) := by
            simp [g, continuous_infinite_balance, add_assoc]
      _ = fun i ↦ (z i : ℝ) := by
            simpa [Function.comp_def, g, continuous_infinite_balance, add_assoc] using hz
  have hsum_support :
      y.sum (fun s b ↦ ρ s * (b : ℝ)) =
        y.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (c⁻¹ * ψ (c • r) - ψ r) := by
    -- Isolate the changed coefficient before comparing `ρ` and `ψ`.
    have hρ_zero (s : Fin q → ℝ) : ρ s * ((0 : NNReal) : ℝ) = 0 := by
      simp [ρ]
    have hψ_zero (s : Fin q → ℝ) : ψ s * ((0 : NNReal) : ℝ) = 0 := by
      simp
    rw [← Finsupp.add_sum_erase' y r (fun s b ↦ ρ s * (b : ℝ)) hρ_zero]
    rw [← Finsupp.add_sum_erase' y r (fun s b ↦ ψ s * (b : ℝ)) hψ_zero]
    have herase_eq :
        (y.erase r).sum (fun s b ↦ ρ s * (b : ℝ)) =
          (y.erase r).sum (fun s b ↦ ψ s * (b : ℝ)) := by
      refine continuousAssignmentSumEqOfEqOnSupport (y := y.erase r) (ρ := ρ) (ψ := ψ) ?_
      intro s hs
      have hs_ne : s ≠ r := by
        intro hs_eq
        subst hs_eq
        simp at hs
      simp [ρ, hs_ne]
    rw [herase_eq]
    simp [ρ, a]
    ring
  have hy_sum :
      y'.sum (fun s b ↦ ψ s * (b : ℝ)) =
        y.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (c⁻¹ * ψ (c • r) - ψ r) := by
    -- The scaled-transfer bridge gives the same correction term.
    simpa [y', a, cInv, mul_comm, mul_left_comm, mul_assoc] using
      continuousInfiniteScaledTransferWeightedSum
        (ρ := ψ) (x := y) (r := r) (c := c) hc hfix
  calc
    1 ≤ x.sum (fun s n ↦ π s * (n : ℝ)) + y'.sum (fun s b ↦ ψ s * (b : ℝ)) :=
      hπψ.one_le hxy'
    _ = x.sum (fun s n ↦ π s * (n : ℝ)) + y.sum (fun s b ↦ ρ s * (b : ℝ)) := by
      rw [hy_sum, hsum_support]

/-- If `0 ≤ ψ r₀`, replacing only `π r₀` by `ψ r₀` preserves validity of a mixed
Gomory–Johnson pair. -/
theorem replace_pi_at_with_psi
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsValidGomoryJohnsonPair f π ψ)
    (r₀ : Fin q → ℝ) (hψr₀ : 0 ≤ ψ r₀) :
    IsValidGomoryJohnsonPair f (fun r ↦ if r = r₀ then ψ r₀ else π r) ψ := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = r₀ then ψ r₀ else π r
  refine
    { nonneg := ?_
      one_le := ?_ }
  · -- Only the integer coefficient at `r₀` changes.
    intro r
    by_cases hr : r = r₀
    · simpa [ρ, hr] using hψr₀
    · simpa [ρ, hr] using hπψ.nonneg r
  · intro x y hxy
    let x' : (Fin q → ℝ) →₀ ℕ := x.erase r₀
    let y' : (Fin q → ℝ) →₀ NNReal := y + Finsupp.single r₀ (x r₀ : NNReal)
    have hvec_zero (s : Fin q → ℝ) : ((0 : ℕ) : ℝ) • s = 0 := by
      simp
    have hρ_zero (s : Fin q → ℝ) : ρ s * ((0 : ℕ) : ℝ) = 0 := by
      simp [ρ]
    have hxy_balance : (x', y') ∈ mixed_integer_relaxation_set f := by
      -- Remove the integer mass at `r₀` and add it back continuously.
      rw [mem_mixed_integer_relaxation_set_iff] at hxy ⊢
      rcases hxy with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hx_sum :
          x.sum (fun r n ↦ (n : ℝ) • r) =
            x'.sum (fun r n ↦ (n : ℝ) • r) + (x r₀ : ℝ) • r₀ := by
        simpa [x', add_comm, add_left_comm, add_assoc] using
          (Finsupp.add_sum_erase' x r₀ (fun r n ↦ (n : ℝ) • r) hvec_zero).symm
      have hy_sum :
          y'.sum (fun r a ↦ (a : ℝ) • r) =
            y.sum (fun r a ↦ (a : ℝ) • r) + (x r₀ : ℝ) • r₀ := by
        have hsingle :
            (Finsupp.single r₀ (x r₀ : NNReal)).sum (fun r a ↦ (a : ℝ) • r) =
              (x r₀ : ℝ) • r₀ := by
          rw [Finsupp.sum_single_index]
          · simp
          · simp
        dsimp [y']
        rw [Finsupp.sum_add_index]
        · simp [hsingle]
        · simp
        · intro s a b₁ b₂
          simp [NNReal.coe_add, add_smul]
      calc
        f + x'.sum (fun r n ↦ (n : ℝ) • r) + y'.sum (fun r a ↦ (a : ℝ) • r) =
            f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r a ↦ (a : ℝ) • r) := by
              rw [hx_sum, hy_sum]
              abel
        _ = fun i ↦ (z i : ℝ) := hz
    have hcut_eq :
        x.sum (fun r n ↦ ρ r * (n : ℝ)) + y.sum (fun r a ↦ ψ r * (a : ℝ)) =
          x'.sum (fun r n ↦ π r * (n : ℝ)) + y'.sum (fun r a ↦ ψ r * (a : ℝ)) := by
      have hx_erase :
          x'.sum (fun r n ↦ ρ r * (n : ℝ)) =
            x'.sum (fun r n ↦ π r * (n : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        have hs_ne : s ≠ r₀ := by
          intro hs_eq
          subst hs_eq
          simp [x'] at hs
        simp [ρ, hs_ne]
      have hx_sum :
          x.sum (fun r n ↦ ρ r * (n : ℝ)) =
            x'.sum (fun r n ↦ π r * (n : ℝ)) + ψ r₀ * (x r₀ : ℝ) := by
        calc
          x.sum (fun r n ↦ ρ r * (n : ℝ)) =
              x'.sum (fun r n ↦ ρ r * (n : ℝ)) + ρ r₀ * (x r₀ : ℝ) := by
                simpa [x', add_comm, add_left_comm, add_assoc] using
                  (Finsupp.add_sum_erase' x r₀ (fun r n ↦ ρ r * (n : ℝ)) hρ_zero).symm
          _ = x'.sum (fun r n ↦ π r * (n : ℝ)) + ψ r₀ * (x r₀ : ℝ) := by
                simpa [ρ] using congrArg (fun t : ℝ ↦ t + ψ r₀ * (x r₀ : ℝ)) hx_erase
      have hy_sum :
          y'.sum (fun r a ↦ ψ r * (a : ℝ)) =
            y.sum (fun r a ↦ ψ r * (a : ℝ)) + ψ r₀ * (x r₀ : ℝ) := by
        have hsingle :
            (Finsupp.single r₀ (x r₀ : NNReal)).sum (fun r a ↦ ψ r * (a : ℝ)) =
              ψ r₀ * (x r₀ : ℝ) := by
          rw [Finsupp.sum_single_index]
          · simp
          · simp
        dsimp [y']
        rw [Finsupp.sum_add_index]
        · simp [hsingle]
        · simp
        · intro s a b₁ b₂
          simp [NNReal.coe_add, left_distrib]
      calc
        x.sum (fun r n ↦ ρ r * (n : ℝ)) + y.sum (fun r a ↦ ψ r * (a : ℝ)) =
            x'.sum (fun r n ↦ π r * (n : ℝ)) + ψ r₀ * (x r₀ : ℝ) +
              y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
              rw [hx_sum]
        _ = x'.sum (fun r n ↦ π r * (n : ℝ)) + y'.sum (fun r a ↦ ψ r * (a : ℝ)) := by
              rw [hy_sum]
              ring
    calc
      1 ≤ x'.sum (fun r n ↦ π r * (n : ℝ)) + y'.sum (fun r a ↦ ψ r * (a : ℝ)) :=
        hπψ.one_le hxy_balance
      _ = x.sum (fun r n ↦ ρ r * (n : ℝ)) + y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
        rw [hcut_eq]

end IsValidGomoryJohnsonPair

namespace IsMinimalValidGomoryJohnsonPair

/-- The continuous coefficient of a minimal valid Gomory–Johnson pair is valid for the
continuous infinite relaxation at the same shift. -/
theorem toContinuousValidFunction
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    IsValidFunctionForContinuousInfiniteRelaxation f ψ :=
  hπψ.toIsValidGomoryJohnsonPair.toContinuousValidFunction

/-- The continuous coefficient of a minimal valid Gomory–Johnson pair vanishes at the
origin, where resetting its value to zero preserves validity. -/
theorem psi_map_zero
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    ψ 0 = 0 := by
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = 0 then 0 else ψ r
  have hψ0_nonneg : 0 ≤ ψ 0 := by
    let r0 : Fin q → ℚ := 0
    change 0 ≤ ψ ((fun _ ↦ (0 : ℝ)) : Fin q → ℝ)
    simpa [r0] using
      (continuousInfiniteValidFunctionNonnegOnRationalVectors
        hπψ.toContinuousValidFunction r0)
  have hρvalid : IsValidGomoryJohnsonPair f π ρ := by
    -- Lower only the continuous coefficient at the origin.
    simpa [ρ] using IsValidGomoryJohnsonPair.reset_psi_zero hπψ.toIsValidGomoryJohnsonPair
  have hρle : ∀ r : Fin q → ℝ, ρ r ≤ ψ r := by
    intro r
    by_cases hr : r = 0
    · simpa [ρ, hr] using hψ0_nonneg
    · simp [ρ, hr]
  have heq := hπψ.eq_of_le hρvalid (fun r ↦ le_rfl) hρle
  have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ 0) heq.2
  simpa [ρ] using hpoint.symm

/-- The continuous coefficient `ψ` of a minimal valid Gomory–Johnson pair is subadditive. -/
theorem psi_subadditive
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    ψ.Subadditive := by
  intro r₁ r₂
  by_contra hlt
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ r
  have hρvalid : IsValidGomoryJohnsonPair f π ρ := by
    -- Lower only the continuous coefficient at `r₁ + r₂`.
    simpa [ρ] using IsValidGomoryJohnsonPair.replace_psi_at_add hπψ.toIsValidGomoryJohnsonPair r₁ r₂
  have hρle : ∀ r : Fin q → ℝ, ρ r ≤ ψ r := by
    intro r
    by_cases hr : r = r₁ + r₂
    · have hstrict : ψ r₁ + ψ r₂ < ψ (r₁ + r₂) := lt_of_not_ge hlt
      simpa [ρ, hr] using le_of_lt hstrict
    · simp [ρ, hr]
  have heq := hπψ.eq_of_le hρvalid (fun r ↦ le_rfl) hρle
  have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ (r₁ + r₂)) heq.2
  have hcontr : ψ r₁ + ψ r₂ = ψ (r₁ + r₂) := by
    simpa [ρ] using hpoint
  linarith

/-- The continuous coefficient `ψ` of a minimal valid Gomory–Johnson pair is positively
homogeneous. -/
theorem psi_positivelyHomogeneous
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    ψ.PositivelyHomogeneous := by
  intro r c hc
  by_cases hr : r = 0
  · -- The origin case reduces to `ψ 0 = 0`.
    simp [hr, psi_map_zero hπψ]
  by_cases hc1 : c = 1
  · simp [hc1]
  let t : Fin q → ℝ := c • r
  have hfix : t ≠ r := by
    intro hfix
    apply hr
    ext i
    have hi := congrArg (fun u : (Fin q → ℝ) ↦ u i) hfix
    have hi' : c * r i = r i := by
      simpa [t, Pi.smul_apply, smul_eq_mul] using hi
    have hmul : (c - 1) * r i = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc1)
  let ρ₁ : (Fin q → ℝ) → ℝ := fun s ↦ if s = r then c⁻¹ * ψ t else ψ s
  have hρ₁valid : IsValidGomoryJohnsonPair f π ρ₁ := by
    -- Lower the continuous coefficient at `r`.
    simpa [ρ₁, t] using
      IsValidGomoryJohnsonPair.replace_psi_at_smul hπψ.toIsValidGomoryJohnsonPair (r := r) (c := c) hc hfix
  have hfirst : ψ r ≤ c⁻¹ * ψ t := by
    by_contra hlt
    have hρ₁le : ∀ s : Fin q → ℝ, ρ₁ s ≤ ψ s := by
      intro s
      by_cases hs : s = r
      · have hstrict : c⁻¹ * ψ t < ψ r := lt_of_not_ge hlt
        simpa [ρ₁, hs] using le_of_lt hstrict
      · simp [ρ₁, hs]
    have heq := hπψ.eq_of_le hρ₁valid (fun s ↦ le_rfl) hρ₁le
    have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ r) heq.2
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
  have hρ₂valid : IsValidGomoryJohnsonPair f π ρ₂ := by
    -- Apply the same scaling argument at `t = c • r` with scalar `c⁻¹`.
    have hscaleInv : c⁻¹ • t = r := by
      simp [t, smul_smul, inv_mul_cancel₀ (ne_of_gt hc)]
    simpa [ρ₂, t, inv_inv, hscaleInv] using
      IsValidGomoryJohnsonPair.replace_psi_at_smul
        hπψ.toIsValidGomoryJohnsonPair (r := t) (c := c⁻¹) hcinv hfixInv
  have hsecond : ψ t ≤ c * ψ r := by
    by_contra hlt
    have hρ₂le : ∀ s : Fin q → ℝ, ρ₂ s ≤ ψ s := by
      intro s
      by_cases hs : s = t
      · have hstrict : c * ψ r < ψ t := lt_of_not_ge hlt
        simpa [ρ₂, hs] using le_of_lt hstrict
      · simp [ρ₂, hs]
    have heq := hπψ.eq_of_le hρ₂valid (fun s ↦ le_rfl) hρ₂le
    have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ t) heq.2
    have hcontr : c * ψ r = ψ t := by
      simpa [ρ₂] using hpoint
    exact (lt_of_not_ge hlt).ne hcontr
  have hfirst' : c * ψ r ≤ ψ t := by
    calc
      c * ψ r ≤ c * (c⁻¹ * ψ t) :=
        mul_le_mul_of_nonneg_left hfirst (le_of_lt hc)
      _ = ψ t := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
  simpa [t, mul_comm] using le_antisymm hsecond hfirst'

/-- The continuous coefficient `ψ` of a minimal valid Gomory–Johnson pair is sublinear. -/
theorem psi_sublinear
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    ψ.Sublinear := by
  -- Package the mixed subadditivity and homogeneity arguments.
  refine ⟨?_, ?_⟩
  · exact psi_subadditive hπψ
  · exact psi_positivelyHomogeneous hπψ

/-- The continuous coefficient `ψ` of a minimal valid Gomory–Johnson pair is pointwise
nonnegative. -/
theorem psi_nonnegative
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ)
    (r : Fin q → ℝ) :
    0 ≤ ψ r := by
  -- First obtain continuity from the mixed sublinear package, then extend rational nonnegativity.
  have hsublinear : ψ.Sublinear := psi_sublinear hπψ
  have hcont : Continuous ψ := Function.Sublinear.continuous hsublinear
  let φ : (Fin q → ℚ) → (Fin q → ℝ) := fun s i ↦ (s i : ℝ)
  have hDense : DenseRange φ := DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hClosed : IsClosed {s : Fin q → ℝ | 0 ≤ ψ s} := by
    exact isClosed_le continuous_const hcont
  have hSubset : Set.range φ ⊆ {s : Fin q → ℝ | 0 ≤ ψ s} := by
    rintro _ ⟨s, rfl⟩
    exact continuousInfiniteValidFunctionNonnegOnRationalVectors
      hπψ.toContinuousValidFunction s
  have hClosureSubset : closure (Set.range φ) ⊆ {s : Fin q → ℝ | 0 ≤ ψ s} :=
    closure_minimal hSubset hClosed
  have hr_closure : r ∈ closure (Set.range φ) := by
    simp [hDense.closure_range]
  exact hClosureSubset hr_closure

/-- In a minimal valid Gomory–Johnson pair, the integer coefficient `π` is pointwise
bounded above by the continuous coefficient `ψ`. -/
theorem pi_le_psi
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    π ≤ ψ := by
  intro r₀
  by_contra hgt
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = r₀ then ψ r₀ else π r
  have hρvalid : IsValidGomoryJohnsonPair f ρ ψ := by
    -- Lower the integer coefficient at `r₀`, now using the earlier proof that `ψ r₀ ≥ 0`.
    simpa [ρ] using
      IsValidGomoryJohnsonPair.replace_pi_at_with_psi
        hπψ.toIsValidGomoryJohnsonPair r₀
        (psi_nonnegative hπψ r₀)
  have hρle : ∀ r : Fin q → ℝ, ρ r ≤ π r := by
    intro r
    by_cases hr : r = r₀
    · have hstrict : ψ r₀ < π r₀ := lt_of_not_ge hgt
      simpa [ρ, hr] using le_of_lt hstrict
    · simp [ρ, hr]
  have heq := hπψ.eq_of_le hρvalid hρle (fun r ↦ le_rfl)
  have hpoint := congrArg (fun τ : (Fin q → ℝ) → ℝ ↦ τ r₀) heq.1
  have hcontr : ψ r₀ = π r₀ := by
    simpa [ρ] using hpoint
  exact (lt_of_not_ge hgt).ne hcontr

/-- The integer and continuous coefficients of a minimal valid Gomory–Johnson pair agree at
`r` if the continuous coefficients at `r` and `z - f - r` sum to the coefficient at
`z - f`, and that coefficient equals one, for an integer vector `z`. -/
theorem pi_eq_psi_of_touching_sum_eq_one
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ)
    (r : Fin q → ℝ) (z : Fin q → ℤ)
    (hsum : ψ r + ψ ((fun i ↦ (z i : ℝ)) - f - r) = ψ ((fun i ↦ (z i : ℝ)) - f))
    (hone : ψ ((fun i ↦ (z i : ℝ)) - f) = 1) :
    π r = ψ r := by
  have hone_le : 1 ≤ π r + ψ ((fun i ↦ (z i : ℝ)) - f - r) := by
    simpa using hπψ.toIsValidGomoryJohnsonPair.one_le
      (singleton_pair_mem_mixed_integer_relaxation_set (f := f) r z)
  exact le_antisymm (hπψ.pi_le_psi r) (by linarith)

end IsMinimalValidGomoryJohnsonPair

/-- Aggregating the continuous part of a mixed feasible point into a single unit atom
and casting the natural assignment to integers gives a feasible point of the pure relaxation. -/
private theorem IsValidGomoryJohnsonPair.aggregated_pure_feasible
    {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ ℕ} {y : (Fin q → ℝ) →₀ NNReal}
    (hxy : (x, y) ∈ mixed_integer_relaxation_set f) :
    nat_assignment_to_int_assignment x +
        Finsupp.single (y.sum (fun r a ↦ (a : ℝ) • r)) (1 : ℤ) ∈
      pure_integer_feasible_set f := by
  let rbar : Fin q → ℝ := y.sum (fun r a ↦ (a : ℝ) • r)
  rw [mem_pure_integer_feasible_set_iff]
  constructor
  · -- Only the aggregated atom changes the natural assignment, and it adds one nonnegative unit.
    intro r
    by_cases hr : r = rbar
    · subst hr
      have hx_nonneg : 0 ≤ (x rbar : ℤ) := by
        exact_mod_cast Nat.zero_le (x rbar)
      simp [rbar]
      linarith
    · simp [rbar, hr]
  · rw [mem_mixed_integer_relaxation_set_iff] at hxy
    rcases hxy with ⟨z, hz⟩
    refine (mem_integerVectors_iff).2 ?_
    refine ⟨z, ?_⟩
    have hxsum :
        (nat_assignment_to_int_assignment x).sum (fun r n ↦ (n : ℝ) • r) =
          x.sum (fun r n ↦ (n : ℝ) • r) := by
      -- The integer-valued lift of the natural assignment keeps the same real weighted sum.
      simpa [nat_assignment_to_int_assignment] using
        (Finsupp.sum_mapRange_index
          (f := fun n : ℕ ↦ (n : ℤ))
          (hf := by simp)
          (g := x)
          (h := fun r (n : ℤ) ↦ (n : ℝ) • r)
          (h0 := fun r ↦ by simp))
    -- Rewrite the pure balance so it matches the original mixed balance exactly.
    calc
      pure_integer_balance f
          (nat_assignment_to_int_assignment x + Finsupp.single rbar (1 : ℤ)) =
          f + x.sum (fun r n ↦ (n : ℝ) • r) + y.sum (fun r a ↦ (a : ℝ) • r) := by
            rw [pure_integer_balance, Finsupp.sum_add_index']
            · simp [hxsum, rbar, add_assoc]
            · simp
            · intro r n₁ n₂
              simp [Int.cast_add, add_smul]
      _ = fun i ↦ (z i : ℝ) := hz

/-- A pure-integer valid coefficient `π` and a sublinear coefficient `ψ` form a valid mixed
Gomory–Johnson pair if `π ≤ ψ` pointwise. -/
theorem IsValidGomoryJohnsonPair.of_pure_valid_sublinear_le
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπ : pure_integer_valid_function f π)
    (hψsub : ψ.Sublinear)
    (hle : π ≤ ψ) :
    IsValidGomoryJohnsonPair f π ψ := by
  refine
    { nonneg := hπ.nonneg
      one_le := ?_ }
  intro x y hxy
  let rbar : Fin q → ℝ := y.sum (fun r a ↦ (a : ℝ) • r)
  have hagg :
      nat_assignment_to_int_assignment x + Finsupp.single rbar (1 : ℤ) ∈
        pure_integer_feasible_set f :=
    IsValidGomoryJohnsonPair.aggregated_pure_feasible hxy
  have hxsum :
      (nat_assignment_to_int_assignment x).sum (fun r n ↦ π r * (n : ℝ)) =
        x.sum (fun r n ↦ π r * (n : ℝ)) := by
    -- The weighted cut sum is unchanged after widening the natural coefficients to integers.
    simpa [nat_assignment_to_int_assignment] using
      (Finsupp.sum_mapRange_index
        (f := fun n : ℕ ↦ (n : ℤ))
        (hf := by simp)
        (g := x)
        (h := fun r (n : ℤ) ↦ π r * (n : ℝ))
        (h0 := fun r ↦ by simp))
  have hagg_sum :
      (nat_assignment_to_int_assignment x + Finsupp.single rbar (1 : ℤ)).sum
          (fun r n ↦ (n : ℝ) * π r) =
        x.sum (fun r n ↦ π r * (n : ℝ)) + π rbar := by
    -- Isolate the single aggregated pure atom from the integer cut sum.
    rw [Finsupp.sum_add_index']
    · simp [hxsum, rbar, mul_comm]
    · simp
    · intro r n₁ n₂
      simp [Int.cast_add, add_mul]
  have hrbar_le :
      π rbar ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
    -- First compare `π` with `ψ`, then use sublinearity on the aggregated continuous support.
    calc
      π rbar ≤ ψ rbar := hle rbar
      _ ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
            simpa [rbar] using Function.Sublinear.map_finsupp_sum_le hψsub y
  calc
    1 ≤ (nat_assignment_to_int_assignment x + Finsupp.single rbar (1 : ℤ)).sum
          (fun r n ↦ (n : ℝ) * π r) :=
      pure_integer_valid_function_one_le_sum hπ hagg
    _ = x.sum (fun r n ↦ π r * (n : ℝ)) + π rbar := hagg_sum
    _ ≤ x.sum (fun r n ↦ π r * (n : ℝ)) +
          y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
            gcongr
    _ = x.sum (fun r n ↦ π r * (n : ℝ)) +
          y.sum (fun r a ↦ ψ r * (a : ℝ)) := rfl

/-- The integer coefficient `π` of a minimal valid Gomory–Johnson pair is minimal valid
for the pure-integer relaxation at the same shift. -/
theorem IsMinimalValidGomoryJohnsonPair.toPureIntegerMinimalValidFunction
    {f : Fin q → ℝ} {π ψ : (Fin q → ℝ) → ℝ}
    (hπψ : IsMinimalValidGomoryJohnsonPair f π ψ) :
    pure_integer_minimal_valid_function f π := by
  refine
    { nonneg := hπψ.nonneg
      one_le_sum := hπψ.toIsValidGomoryJohnsonPair.toPureIntegerValidFunction.one_le_sum
      eq_of_le := ?_ }
  intro π' hπ' hle'
  have hπ'ψ :
      IsValidGomoryJohnsonPair f π' ψ :=
    IsValidGomoryJohnsonPair.of_pure_valid_sublinear_le
      hπ' hπψ.psi_sublinear (fun r ↦ (hle' r).trans (hπψ.pi_le_psi r))
  -- Compare `(π', ψ)` directly against the minimal mixed pair.
  exact (hπψ.eq_of_le hπ'ψ hle' (fun r ↦ le_rfl)).1
