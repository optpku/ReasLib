/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ContinuousInfiniteRelaxation
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! Assignment perturbations for the continuous infinite relaxation. -/

public section

open scoped IntegerVectorNotation

variable {q : ℕ}

/-- If two coefficient functions agree on `y.support`, then they yield the same cut sum against
`y`. -/
lemma continuousAssignmentSumEqOfEqOnSupport
    {y : (Fin q → ℝ) →₀ NNReal} {ρ ψ : (Fin q → ℝ) → ℝ}
    (h_eq : ∀ s ∈ y.support, ρ s = ψ s) :
    y.sum (fun s a ↦ ρ s * (a : ℝ)) = y.sum (fun s a ↦ ψ s * (a : ℝ)) := by
  -- Rewrite both sums over the same finite support and compare pointwise.
  rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl (fun s hs ↦ by rw [h_eq s hs])

/-- Resetting only the value at the origin to zero preserves validity for the continuous infinite
relaxation. -/
lemma IsValidFunctionForContinuousInfiniteRelaxation.reset_zero
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ) :
    IsValidFunctionForContinuousInfiniteRelaxation f (fun r ↦ if r = 0 then 0 else ψ r) := by
  classical
  refine { one_le := ?_ }
  intro x hx
  have hx_lattice : continuous_infinite_balance f x ∈ ℤ^q :=
    hx.balance_mem_integerVectors
  have herase_balance :
      continuous_infinite_balance f (x.erase 0) = continuous_infinite_balance f x := by
    -- Erasing the origin preserves the balance because the origin contributes zero.
    ext i
    rw [continuous_infinite_balance_apply, continuous_infinite_balance_apply]
    have hsum :
        (x.erase 0).sum (fun r a ↦ (a : ℝ) * r i) =
          x.sum (fun r a ↦ (a : ℝ) * r i) := by
      rw [← Finsupp.add_sum_erase' x 0 (fun r a ↦ (a : ℝ) * r i) (fun r ↦ by simp)]
      simp
    rw [hsum]
  have herase_feasible : IsContinuousInfiniteRelaxationFeasible f (x.erase 0) := by
    refine ⟨?_⟩
    simpa [herase_balance] using hx_lattice
  have herase_sum :
      (x.erase 0).sum (fun r a ↦ (if r = 0 then 0 else ψ r) * (a : ℝ)) =
        (x.erase 0).sum (fun r a ↦ ψ r * (a : ℝ)) :=
    continuousAssignmentSumEqOfEqOnSupport (y := x.erase 0)
      (ρ := fun r ↦ if r = 0 then 0 else ψ r) (ψ := ψ) <| by
        intro r hr
        have hr0 : r ≠ 0 := by
          intro hr0
          subst hr0
          simp at hr
        simp [hr0]
  have hsum_eq :
      x.sum (fun r a ↦ (if r = 0 then 0 else ψ r) * (a : ℝ)) =
        (x.erase 0).sum (fun r a ↦ ψ r * (a : ℝ)) := by
    -- Split off the origin coefficient and then discard it because the reset value is zero.
    calc
      x.sum (fun r a ↦ (if r = 0 then 0 else ψ r) * (a : ℝ)) =
          (x.erase 0).sum (fun r a ↦ (if r = 0 then 0 else ψ r) * (a : ℝ)) := by
            rw [← Finsupp.add_sum_erase' x 0
              (fun r a ↦ (if r = 0 then 0 else ψ r) * (a : ℝ)) (fun r ↦ by simp)]
            simp
      _ = (x.erase 0).sum (fun r a ↦ ψ r * (a : ℝ)) := herase_sum
  rw [hsum_eq]
  exact continuous_infinite_valid_function_one_le hψ herase_feasible

/-- Splitting the mass at `r₁ + r₂` into equal masses at `r₁` and `r₂` changes the weighted sum
by that mass times `ρ r₁ + ρ r₂ - ρ (r₁ + r₂)`. -/
lemma continuousInfiniteSplitWeightedSum
    {ρ : (Fin q → ℝ) → ℝ} {x : (Fin q → ℝ) →₀ NNReal} {r₁ r₂ : Fin q → ℝ} :
    let a := x (r₁ + r₂)
    let y := x.erase (r₁ + r₂) + Finsupp.single r₁ a + Finsupp.single r₂ a
    y.sum (fun s b ↦ ρ s * (b : ℝ)) =
      x.sum (fun s b ↦ ρ s * (b : ℝ)) +
        (a : ℝ) * (ρ r₁ + ρ r₂ - ρ (r₁ + r₂)) := by
  -- Expose the two added singleton terms, then recover the erased source coefficient from `x`.
  dsimp
  rw [Finsupp.sum_add_index]
  · rw [Finsupp.sum_add_index]
    · rw [← Finsupp.add_sum_erase' x (r₁ + r₂) (fun s b ↦ ρ s * (b : ℝ)) (fun s ↦ by simp)]
      simp
      ring
    · simp
    · intro s b₁ b₂
      simp [NNReal.coe_add, left_distrib]
  · simp
  · intro s b₁ b₂
    simp [NNReal.coe_add, left_distrib]

/-- Splitting the coefficient at `r₁ + r₂` into coefficients at `r₁` and `r₂` preserves the
balance vector. -/
lemma continuousInfiniteSplitBalance
    {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ NNReal} {r₁ r₂ : Fin q → ℝ} :
    let a := x (r₁ + r₂)
    let y := x.erase (r₁ + r₂) + Finsupp.single r₁ a + Finsupp.single r₂ a
    continuous_infinite_balance f y = continuous_infinite_balance f x := by
  -- Evaluate coordinates and reuse the split weighted-sum normal form once.
  ext i
  have hsum :=
    continuousInfiniteSplitWeightedSum (ρ := fun s : Fin q → ℝ ↦ s i) (x := x) (r₁ := r₁) (r₂ := r₂)
  calc
    continuous_infinite_balance f
        (x.erase (r₁ + r₂) + Finsupp.single r₁ (x (r₁ + r₂)) +
          Finsupp.single r₂ (x (r₁ + r₂))) i =
        f i + ((x.erase (r₁ + r₂) + Finsupp.single r₁ (x (r₁ + r₂)) +
          Finsupp.single r₂ (x (r₁ + r₂))).sum (fun s b ↦ s i * (b : ℝ))) := by
          rw [continuous_infinite_balance_apply]
          simp [mul_comm]
    _ = f i + (x.sum (fun s b ↦ s i * (b : ℝ)) +
          (x (r₁ + r₂) : ℝ) * (r₁ i + r₂ i - (r₁ + r₂) i)) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using congrArg (fun z : ℝ ↦ f i + z) hsum
    _ = continuous_infinite_balance f x i := by
          rw [continuous_infinite_balance_apply]
          simp [mul_comm]

/-- Replacing the value at `r₁ + r₂` by `ψ r₁ + ψ r₂` preserves validity for the continuous
infinite relaxation. -/
lemma IsValidFunctionForContinuousInfiniteRelaxation.replace_at_add
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (r₁ r₂ : Fin q → ℝ) :
    IsValidFunctionForContinuousInfiniteRelaxation f
      (fun r ↦ if r = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ r) := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun r ↦ if r = r₁ + r₂ then ψ r₁ + ψ r₂ else ψ r
  refine { one_le := ?_ }
  intro x hx
  let a : NNReal := x (r₁ + r₂)
  let y : (Fin q → ℝ) →₀ NNReal :=
    x.erase (r₁ + r₂) + Finsupp.single r₁ a + Finsupp.single r₂ a
  have hx_lattice : continuous_infinite_balance f x ∈ ℤ^q :=
    hx.balance_mem_integerVectors
  have hy_balance : continuous_infinite_balance f y = continuous_infinite_balance f x := by
    -- Splitting the mass leaves the balance unchanged.
    simpa [y, a] using
      continuousInfiniteSplitBalance (f := f) (x := x) (r₁ := r₁) (r₂ := r₂)
  have hy_feasible : IsContinuousInfiniteRelaxationFeasible f y := by
    refine ⟨?_⟩
    simpa [hy_balance] using hx_lattice
  have hsum_support :
      x.sum (fun s b ↦ ρ s * (b : ℝ)) =
        x.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (ψ r₁ + ψ r₂ - ψ (r₁ + r₂)) := by
    -- Isolate the changed coefficient before comparing `ρ` and `ψ`.
    rw [← Finsupp.add_sum_erase' x (r₁ + r₂) (fun s b ↦ ρ s * (b : ℝ)) (fun s ↦ by simp)]
    rw [← Finsupp.add_sum_erase' x (r₁ + r₂) (fun s b ↦ ψ s * (b : ℝ)) (fun s ↦ by simp)]
    have herase_eq :
        (x.erase (r₁ + r₂)).sum (fun s b ↦ ρ s * (b : ℝ)) =
          (x.erase (r₁ + r₂)).sum (fun s b ↦ ψ s * (b : ℝ)) :=
      continuousAssignmentSumEqOfEqOnSupport (y := x.erase (r₁ + r₂))
        (ρ := ρ) (ψ := ψ) <| by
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
      y.sum (fun s b ↦ ψ s * (b : ℝ)) =
        x.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (ψ r₁ + ψ r₂ - ψ (r₁ + r₂)) := by
    -- The split contributes the same correction as the coefficient replacement.
    simpa [y, a, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      continuousInfiniteSplitWeightedSum (ρ := ψ) (x := x) (r₁ := r₁) (r₂ := r₂)
  calc
    1 ≤ y.sum (fun s b ↦ ψ s * (b : ℝ)) :=
      continuous_infinite_valid_function_one_le hψ hy_feasible
    _ = x.sum (fun s b ↦ ρ s * (b : ℝ)) := by
      rw [hy_sum, hsum_support]

/-- Moving the mass at `r` to `c • r` and scaling it by `c⁻¹` changes the weighted sum by the
original mass times `c⁻¹ * ρ (c • r) - ρ r` for positive `c` with `c • r ≠ r`. -/
lemma continuousInfiniteScaledTransferWeightedSum
    {ρ : (Fin q → ℝ) → ℝ} {x : (Fin q → ℝ) →₀ NNReal} {r : Fin q → ℝ} {c : ℝ}
    (hc : 0 < c) (_hfix : c • r ≠ r) :
    let a : NNReal := x r
    let cInv : NNReal := ⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩
    let t : Fin q → ℝ := c • r
    let y : (Fin q → ℝ) →₀ NNReal := x.erase r + Finsupp.single t (cInv * a)
    y.sum (fun s b ↦ ρ s * (b : ℝ)) =
      x.sum (fun s b ↦ ρ s * (b : ℝ)) +
        (a : ℝ) * (c⁻¹ * ρ (c • r) - ρ r) := by
  -- Expose the moved singleton and recover the erased source coefficient from `x`.
  dsimp
  rw [Finsupp.sum_add_index]
  · have hsingle :
        (Finsupp.single (c • r) (⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩ * x r)).sum
          (fun s b ↦ ρ s * (b : ℝ)) =
          c⁻¹ * (x r : ℝ) * ρ (c • r) := by
      rw [Finsupp.sum_single_index]
      · change ρ (c • r) * (((⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩ : NNReal) : ℝ) * (x r : ℝ)) =
            c⁻¹ * (x r : ℝ) * ρ (c • r)
        simp [mul_comm, mul_left_comm]
      · simp
    rw [hsingle]
    rw [← Finsupp.add_sum_erase' x r (fun s b ↦ ρ s * (b : ℝ)) (fun s ↦ by simp)]
    ring
  · simp
  · intro s b₁ b₂
    simp [NNReal.coe_add, left_distrib]

/-- Moving the mass at `r` to `c • r` and scaling it by `c⁻¹` changes the balance by the original
mass times the displacement `c⁻¹ • (c • r) - r` for positive `c` with `c • r ≠ r`. -/
lemma continuousInfiniteScaledTransferBalance
    {f : Fin q → ℝ} {x : (Fin q → ℝ) →₀ NNReal} {r : Fin q → ℝ} {c : ℝ}
    (hc : 0 < c) (hfix : c • r ≠ r) :
    let a : NNReal := x r
    let cInv : NNReal := ⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩
    let y : (Fin q → ℝ) →₀ NNReal := x.erase r + Finsupp.single (c • r) (cInv * a)
    continuous_infinite_balance f y =
      continuous_infinite_balance f x + (a : ℝ) • (c⁻¹ • (c • r) - r) := by
  -- Evaluate coordinates and reuse the scaled weighted-sum normal form once.
  ext i
  have hsum :=
    continuousInfiniteScaledTransferWeightedSum
      (ρ := fun s : Fin q → ℝ ↦ s i) (x := x) (r := r) (c := c) hc hfix
  calc
    continuous_infinite_balance f
        (x.erase r + Finsupp.single (c • r)
          (⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩ * x r)) i =
        f i + ((x.erase r + Finsupp.single (c • r)
          (⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩ * x r)).sum (fun s b ↦ s i * (b : ℝ))) := by
          rw [continuous_infinite_balance_apply]
          simp [mul_comm]
    _ = f i + (x.sum (fun s b ↦ s i * (b : ℝ)) +
          (x r : ℝ) * (c⁻¹ * (c • r) i - r i)) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using congrArg (fun z : ℝ ↦ f i + z) hsum
    _ = (continuous_infinite_balance f x + (x r : ℝ) • (c⁻¹ • (c • r) - r)) i := by
          simp [continuous_infinite_balance, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Finsupp.sum_apply', mul_comm, mul_assoc]
          ring

/-- Replacing the value at `r` by `c⁻¹ * ψ (c • r)` preserves validity for the continuous infinite
relaxation when `c` is positive and `c • r ≠ r`. -/
lemma IsValidFunctionForContinuousInfiniteRelaxation.replace_at_smul
    {f : Fin q → ℝ} {ψ : (Fin q → ℝ) → ℝ} {r : Fin q → ℝ} {c : ℝ}
    (hψ : IsValidFunctionForContinuousInfiniteRelaxation f ψ)
    (hc : 0 < c) (hfix : c • r ≠ r) :
    IsValidFunctionForContinuousInfiniteRelaxation f
      (fun s ↦ if s = r then c⁻¹ * ψ (c • r) else ψ s) := by
  classical
  let ρ : (Fin q → ℝ) → ℝ := fun s ↦ if s = r then c⁻¹ * ψ (c • r) else ψ s
  refine { one_le := ?_ }
  intro x hx
  let a : NNReal := x r
  let cInv : NNReal := ⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩
  let y : (Fin q → ℝ) →₀ NNReal := x.erase r + Finsupp.single (c • r) (cInv * a)
  have hx_lattice : continuous_infinite_balance f x ∈ ℤ^q :=
    hx.balance_mem_integerVectors
  have hy_balance :
      continuous_infinite_balance f y =
        continuous_infinite_balance f x + (a : ℝ) • (c⁻¹ • (c • r) - r) := by
    -- The scaled transfer gives an explicit displacement in the balance.
    simpa [y, a, cInv] using
      continuousInfiniteScaledTransferBalance (f := f) (x := x) (r := r) (c := c) hc hfix
  have hscale : c⁻¹ • (c • r) = r := by
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  have hy_feasible : IsContinuousInfiniteRelaxationFeasible f y := by
    refine ⟨?_⟩
    simpa [hy_balance, hscale] using hx_lattice
  have hsum_support :
      x.sum (fun s b ↦ ρ s * (b : ℝ)) =
        x.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (c⁻¹ * ψ (c • r) - ψ r) := by
    -- Isolate the changed source coefficient before comparing `ρ` and `ψ`.
    rw [← Finsupp.add_sum_erase' x r (fun s b ↦ ρ s * (b : ℝ)) (fun s ↦ by simp)]
    rw [← Finsupp.add_sum_erase' x r (fun s b ↦ ψ s * (b : ℝ)) (fun s ↦ by simp)]
    have herase_eq :
        (x.erase r).sum (fun s b ↦ ρ s * (b : ℝ)) =
          (x.erase r).sum (fun s b ↦ ψ s * (b : ℝ)) :=
      continuousAssignmentSumEqOfEqOnSupport (y := x.erase r) (ρ := ρ) (ψ := ψ) <| by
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
      y.sum (fun s b ↦ ψ s * (b : ℝ)) =
        x.sum (fun s b ↦ ψ s * (b : ℝ)) +
          (a : ℝ) * (c⁻¹ * ψ (c • r) - ψ r) := by
    -- The scaled transfer contributes the same correction as the coefficient replacement.
    simpa [y, a, cInv, mul_comm, mul_left_comm, mul_assoc] using
      continuousInfiniteScaledTransferWeightedSum
        (ρ := ψ) (x := x) (r := r) (c := c) hc hfix
  calc
    1 ≤ y.sum (fun s b ↦ ψ s * (b : ℝ)) :=
      continuous_infinite_valid_function_one_le hψ hy_feasible
    _ = x.sum (fun s b ↦ ρ s * (b : ℝ)) := by
      rw [hy_sum, hsum_support]
