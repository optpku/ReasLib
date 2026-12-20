/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.ForwardDiff
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.StateSignals
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.DiscountedLagSupply
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.OrbitHistory
import Mathlib.Tactic.Module

/-!
# Initialization corrections for the ADMM lag supply

The graph positions and normals start at the first generated update, and the
residual is the forward difference of the scaled multiplier history. The
corresponding auxiliary sequences obtained by shifting the histories and
padding with zero agree at positive indices. Discounted square summability
thus transfers from the shifted histories to the actual signals.

For lag length `ℓ`, the two supplies agree from index `ℓ + 1`. The
discount-independent initialization error records the absolute supply
differences on that finite prefix and the weighted residual-energy difference
at index zero.
-/

@[expose] public section

namespace ADMM.UnitCircle.Initialized

open ADMM.ConvergenceProof Supply
open scoped BigOperators

noncomputable section

/-- The two actual generated graph-position sequences, with time zero the first update. -/
def actualPoint {m : ℕ} (η w : ℕ → Fin m → ℝ) (b : Fin 2) : ℕ → Fin m → ℝ :=
  if b = 0 then generatedPosition η w .F else generatedPosition η w .J

/-- The generated graph normals at update `k + 1` for step parameter `γ`,
with block zero selecting `F` and block one selecting `J`. -/
def actualNormal {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ) (b : Fin 2) : ℕ → Fin m → ℝ :=
  if b = 0 then generatedNormal γ η w .F else generatedNormal γ η w .J

/-- The residual at the generated update `k + 1` is the forward difference `w (k + 1) - w k`. -/
def actualResidual {m : ℕ} (w : ℕ → Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  fwdDiff (1 : ℕ) w k

/-- Dropping the initial state changes the generated positions only at the first update. -/
theorem auxPoint_eq_actual_after_zero {m : ℕ} (η w : ℕ → Fin m → ℝ) (b : Fin 2)
    (k : ℕ) (hk : 0 < k) :
    auxPoint (fun j ↦ η (j + 1)) (fun j ↦ w (j + 1)) b k = actualPoint η w b k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  by_cases hb : b = 0 <;>
    simp [auxPoint, auxResidual, actualPoint, hb, generatedPosition, zeroDelay_add]

/-- The auxiliary graph normals obtained by dropping the initial state agree with
the actual graph normals at every positive index in both blocks. -/
theorem auxNormal_eq_actual_after_zero {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ)
    (b : Fin 2) (k : ℕ) (hk : 0 < k) :
    auxNormal γ (fun j ↦ η (j + 1)) (fun j ↦ w (j + 1)) b k =
      actualNormal γ η w b k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  by_cases hb : b = 0 <;>
    simp [auxNormal, auxMultiplier, actualNormal, hb,
      generatedNormal, generatedPosition, zeroDelay_add] <;> module

/-- The auxiliary and actual residuals agree after their single initial correction. -/
theorem auxResidual_eq_actual_after_zero {m : ℕ} (w : ℕ → Fin m → ℝ)
    (k : ℕ) (hk : 1 ≤ k) :
    auxResidual (fun j ↦ w (j + 1)) k = actualResidual w k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [auxResidual, actualResidual, fwdDiff, zeroDelay_add]

/-- If both histories shifted by one index are discounted square summable, then the
actual graph-position signal is discounted square summable in each block. -/
theorem actualPoint_squareSummable {m : ℕ} {α : ℝ} (η w : ℕ → Fin m → ℝ)
    (hη : SquareSummable α (fun k ↦ η (k + 1)))
    (hw : SquareSummable α (fun k ↦ w (k + 1))) (b : Fin 2) :
    SquareSummable α (actualPoint η w b) :=
  (auxPoint_summable hη hw b).of_eq_after_zero
    (fun k hk ↦ (auxPoint_eq_actual_after_zero η w b k hk).symm)

/-- If both histories shifted by one index are discounted square summable, then the
actual graph-normal signal for step parameter `γ` is discounted square summable in each block. -/
theorem actualNormal_squareSummable {m : ℕ} {α : ℝ} (γ : ℝ) (η w : ℕ → Fin m → ℝ)
    (hη : SquareSummable α (fun k ↦ η (k + 1)))
    (hw : SquareSummable α (fun k ↦ w (k + 1))) (b : Fin 2) :
    SquareSummable α (actualNormal γ η w b) :=
  (auxNormal_summable hη hw γ b).of_eq_after_zero
    (fun k hk ↦ (auxNormal_eq_actual_after_zero γ η w b k hk).symm)

/-- Discounted state membership gives discounted actual residual membership,
with the arbitrary initial multiplier retained as a finite correction. -/
theorem weighted_actualResidual_summable {m : ℕ} {α : ℝ} (w : ℕ → Fin m → ℝ)
    (hw : SquareSummable α (fun k ↦ w (k + 1))) : SquareSummable α (actualResidual w) :=
  (auxResidual_summable hw).of_eq_after_zero
    (fun k hk ↦ (auxResidual_eq_actual_after_zero w k (by omega)).symm)

/-- The finite-lag supply at index `k`, summed over both blocks using the actual
generated graph positions and normals. -/
def actualSupply {m ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ) (η w : ℕ → Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin 2, blockSupply c b (actualPoint η w b) (actualNormal γ η w b) k

/-- The finite-lag supply at index `k`, summed over both blocks using the zero-padded
auxiliary point and normal signals from the histories shifted by one update. -/
def auxSupply {m ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ) (η w : ℕ → Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin 2, blockSupply c b
    (auxPoint (fun j ↦ η (j + 1)) (fun j ↦ w (j + 1)) b)
    (auxNormal γ (fun j ↦ η (j + 1)) (fun j ↦ w (j + 1)) b) k

/-- The total auxiliary and actual supplies agree from index `ℓ + 1`,
so any discrepancy is confined to the preceding finite prefix. -/
theorem auxSupply_eq_actual_after_prefix {m ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ)
    (η w : ℕ → Fin m → ℝ) (k : ℕ) (hk : ℓ + 1 ≤ k) :
    auxSupply c γ η w k = actualSupply c γ η w k := by
  apply Finset.sum_congr rfl
  intro b _
  apply blockSupply_eq_after_prefix c b _ _ _ _
    (auxPoint_eq_actual_after_zero η w b) (auxNormal_eq_actual_after_zero γ η w b) k hk

/-- The initialization error is the sum of the absolute supply discrepancies on the first
`ℓ + 1` indices plus `c.epsilon` times the absolute residual-energy discrepancy at index zero.
It does not depend on the discount parameter. -/
def initializationError {m ℓ : ℕ} (c : LagWeights ℓ) (γ : ℝ)
    (η w : ℕ → Fin m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (ℓ + 1), |auxSupply c γ η w k - actualSupply c γ η w k|) +
    c.epsilon * |coordinateSquare (auxResidual (fun j ↦ w (j + 1)) 0) -
      coordinateSquare (actualResidual w 0)|

end

end ADMM.UnitCircle.Initialized
