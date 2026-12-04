/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.History
public import ReasLib.Optimization.Problems.ADMM.SubgradientGraph
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Finite histories of reduced ADMM trajectories

Moving windows store the reduced ADMM states newest first, using the
negated second constraint image and the scaled multiplier. Consecutive
multiplier differences recover the feasibility residual, and the windows
recover the positions and normals of both subgradient graphs at the
corresponding steps. The module also records how these data translate
under recentering and how consecutive state and objective-value histories
overlap.
-/

public section

open ADMM.FiniteMemory

namespace ADMM.ConvergenceProof

/-- A moving newest-first history whose oldest entry is at time `k`. -/
@[expose] def generatedHistory {m ℓ : ℕ} (η w : ℕ → Fin m → ℝ) (k : ℕ) :
    (Fin (ℓ + 2) × Fin 2) → Fin m → ℝ :=
  fun i ↦ if i.2 = 0 then η (k + i.1.rev.val) else w (k + i.1.rev.val)

/-- The generated graph position at step `k + 1`, in normalized coordinates. -/
@[expose] def generatedPosition {m : ℕ} (η w : ℕ → Fin m → ℝ) (b : Block) (k : ℕ) : Fin m → ℝ :=
  match b with
  | .F => η (k + 1) + (w (k + 1) - w k)
  | .J => η (k + 1)

/-- The generated graph normal at step `k + 1`, in normalized coordinates. -/
@[expose] def generatedNormal {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ)
    (b : Block) (k : ℕ) : Fin m → ℝ :=
  match b with
  | .F => η k - γ • w k - generatedPosition η w .F k
  | .J => γ • w k + (w (k + 1) - w k)

/-- The stationary normal formula is `-γ • wBar` for block `F` and
`γ • wBar` for block `J`, for any step parameter and scaled multiplier. -/
@[expose] def stationaryNormal {m : ℕ} (γ : ℝ) (wBar : Fin m → ℝ) (b : Block) : Fin m → ℝ :=
  match b with
  | .F => -γ • wBar
  | .J => γ • wBar

/-- Recentering both state sequences by fixed reference vectors subtracts
the position reference `ηBar` from each generated graph position. -/
theorem generatedPosition_translate {m : ℕ} (η w : ℕ → Fin m → ℝ)
    (ηBar wBar : Fin m → ℝ) (b : Block) (k : ℕ) :
    generatedPosition (fun j ↦ η j - ηBar) (fun j ↦ w j - wBar) b k =
      generatedPosition η w b k - ηBar := by
  cases b <;> dsimp [generatedPosition] <;> module

/-- Recentering both state sequences by fixed reference vectors subtracts
the stationary normal at the multiplier reference `wBar`. -/
theorem generatedNormal_translate {m : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ)
    (ηBar wBar : Fin m → ℝ) (b : Block) (k : ℕ) :
    generatedNormal γ (fun j ↦ η j - ηBar) (fun j ↦ w j - wBar) b k =
      generatedNormal γ η w b k - stationaryNormal γ wBar b := by
  cases b <;> dsimp [generatedNormal, generatedPosition, stationaryNormal] <;> module

/-- Adjacent moving histories overlap on their common states. -/
theorem generatedHistory_shift {m ℓ : ℕ} (η w : ℕ → Fin m → ℝ)
    (k : ℕ) (i : Fin (ℓ + 1) × Fin 2) :
    generatedHistory η w (k + 1) (i.1.succ, i.2) =
      generatedHistory η w k (i.1.castSucc, i.2) := by
  have htime : (k + 1) + i.1.succ.rev.val = k + i.1.castSucc.rev.val := by
    simpa only [Fin.rev_succ, Fin.rev_castSucc, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
      Nat.add_right_comm k 1 i.1.rev.val
  simp only [generatedHistory, htime]

/-- The history residual is the consecutive difference of scaled multipliers. -/
theorem generatedHistory_residual {m ℓ : ℕ} (η w : ℕ → Fin m → ℝ)
    (k : ℕ) (j : Fin (ℓ + 1)) :
    FiniteMemory.residual (generatedHistory η w k) j =
      w (k + j.rev.val + 1) - w (k + j.rev.val) := by
  simp [FiniteMemory.residual, generatedHistory, Fin.rev_castSucc, Fin.rev_succ,
    Nat.add_assoc]

/-- Graph positions extracted from a moving history are the generated orbit
positions at the corresponding positive step. -/
theorem generatedHistory_position {m ℓ : ℕ} (η w : ℕ → Fin m → ℝ)
    (b : Block) (k : ℕ) (j : Fin (ℓ + 1)) :
    graphPosition b (generatedHistory η w k) j =
      generatedPosition η w b (k + j.rev.val) := by
  cases b <;>
    simp [graphPosition, FiniteMemory.residual, generatedHistory, generatedPosition,
      Fin.rev_castSucc, Fin.rev_succ, Nat.add_assoc]

/-- The extracted graph normals use the same generated time as the positions. -/
theorem generatedHistory_normal {m ℓ : ℕ} (γ : ℝ) (η w : ℕ → Fin m → ℝ)
    (b : Block) (k : ℕ) (j : Fin (ℓ + 1)) :
    graphNormal γ b (generatedHistory η w k) j =
      generatedNormal γ η w b (k + j.rev.val) := by
  cases b <;>
    simp [graphNormal, graphPosition, FiniteMemory.residual, generatedHistory, generatedNormal,
      generatedPosition, Fin.rev_castSucc, Fin.rev_succ, Nat.add_assoc]

/-- The predecessor interpolation position is a generated position, after
selecting one coordinate. -/
theorem generatedHistory_interpolationPosition {m ℓ : ℕ}
    (η w : ℕ → Fin m → ℝ) (b : Block) (k : ℕ) (j : Fin ℓ) (a : Fin m) :
    interpolationPosition b (some j)
      (fun i ↦ generatedHistory η w k (i.1.succ, i.2) a) =
      generatedPosition η w b (k + j.rev.val) a := by
  cases b <;>
    simp [interpolationPosition, generatedHistory, generatedPosition, Fin.rev_castSucc,
      Fin.rev_succ, Nat.add_assoc]
  ring

/-- The predecessor interpolation normal is the corresponding generated normal. -/
theorem generatedHistory_interpolationNormal {m ℓ : ℕ}
    (γ : ℝ) (η w : ℕ → Fin m → ℝ) (b : Block) (k : ℕ) (j : Fin ℓ) (a : Fin m) :
    interpolationNormal γ b (some j)
      (fun i ↦ generatedHistory η w k (i.1.succ, i.2) a) =
      generatedNormal γ η w b (k + j.rev.val) a := by
  cases b <;>
    simp [interpolationNormal, interpolationPosition, generatedHistory,
      generatedPosition, generatedNormal, Fin.rev_castSucc, Fin.rev_succ,
      Nat.add_assoc] <;> ring

/-- The real tilted value history uses only positive generated steps. -/
@[expose] noncomputable def generatedValues {m ℓ : ℕ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (k : ℕ) (b : Block) (j : Fin (ℓ + 1)) : ℝ :=
  tiltedValue (f b) 0 0 (generatedPosition η w b (k + j.rev.val))

/-- Adjacent generated value histories agree on the steps they have in common. -/
theorem generatedValues_shift {m ℓ : ℕ}
    (f : Block → (Fin m → ℝ) → EReal) (η w : ℕ → Fin m → ℝ)
    (k : ℕ) (b : Block) (j : Fin ℓ) :
    generatedValues f η w (k + 1) b j.succ = generatedValues f η w k b j.castSucc := by
  have htime : (k + 1) + j.succ.rev.val = k + j.castSucc.rev.val := by
    simpa only [Fin.rev_succ, Fin.rev_castSucc, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
      Nat.add_right_comm k 1 j.rev.val
  simp only [generatedValues, htime]

end ADMM.ConvergenceProof
