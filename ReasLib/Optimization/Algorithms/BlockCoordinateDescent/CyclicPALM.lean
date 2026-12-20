/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import ReasLib.Analysis.Normed.Lp.CoordinateSlice
public import ReasLib.Analysis.Normed.Lp.PrefixMix
public import ReasLib.Logic.Function.Trajectory
public import ReasLib.Optimization.Proximal.WithTop

/-!
# Cyclic PALM on a finite product

A cyclic proximal alternating linearized minimization sweep visits the
Euclidean blocks in order. At each stage it linearizes the smooth
coupling in the active block and applies the proximal map of that
block's penalty. The gradient and slice modulus use the mixed state
with earlier blocks updated and later blocks held at their previous
values. The run characterization gives the corresponding coordinate
recurrence for more than two blocks with multipliers greater than one.
-/

public section

namespace PALM

variable {q : ℕ} {n : Fin (q + 1) → ℕ}
  (cost : (i : Fin (q + 1)) → EuclideanSpace ℝ (Fin (n i)) → WithTop ℝ)
  (coupling : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))) → ℝ)
  (L : (i : Fin (q + 1)) → ((j : Fin q) → EuclideanSpace ℝ (Fin (n (i.succAbove j)))) → NNReal)
  (γ : Fin (q + 1) → ℝ)

/-- The legal successors of `old` under a cyclic PALM sweep. Each proximal update fixes the
earlier blocks at their new values and the later blocks at their old values. -/
@[expose] def blockStep (old : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) :
    Set (PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) :=
  {next | ∀ i : Fin (q + 1),
    let before := mixBlocks old next i.castSucc
    let frozen := i.removeNth before.ofLp
    let c : ℝ := γ i * L i frozen
    0 < c ∧ next i ∈ Moreau.prox (cost i) c
      (old i - c⁻¹ • gradient (blockSlice coupling i frozen) (before i))}

/-- Sweep membership is equivalent to the proximal rule with a positive coefficient at each
block, with the Lipschitz modulus and slice gradient taken before updating that block. -/
theorem mem_blockStep_iff (old next : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) :
    next ∈ blockStep cost coupling L γ old ↔
      ∀ i : Fin (q + 1),
        let before := mixBlocks old next i.castSucc
        let frozen := i.removeNth before.ofLp
        let c : ℝ := γ i * L i frozen
        0 < c ∧ next i ∈ Moreau.prox (cost i) c
          (old i - c⁻¹ • gradient (blockSlice coupling i frozen) (before i)) := by
  -- Sweep membership reduces to the defining proximal rule at each strict prefix cut.
  rfl

/-- A finite-block PALM run is a trajectory of cyclic sweeps initialized at `start`. -/
@[expose] def IsBlockRun (start : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))))
    (z : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) : Prop :=
  z 0 = start ∧ Function.IsTrajectory (blockStep cost coupling L γ) z

/-- An initialized PALM run starts at the prescribed point and makes a legal sweep at each
successive pair of iterates. -/
theorem isBlockRun_iff (start : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))))
    (z : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) :
    IsBlockRun cost coupling L γ start z ↔
      z 0 = start ∧ ∀ k : ℕ, z (k + 1) ∈ blockStep cost coupling L γ (z k) := by
  -- The trajectory records each legal sweep at `Nat.succ k`, definitionally `k + 1`.
  rfl

/-- For more than two blocks and multipliers greater than one, a cyclic PALM run
from an arbitrary start is characterized by the ordered proximal updates. -/
theorem isBlockRun_iff_prox {q : ℕ} {n : Fin (q + 1) → ℕ}
    (cost : (i : Fin (q + 1)) → EuclideanSpace ℝ (Fin (n i)) → WithTop ℝ)
    (coupling : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))) → ℝ)
    (L : (i : Fin (q + 1)) → ((j : Fin q) → EuclideanSpace ℝ (Fin (n (i.succAbove j)))) → NNReal)
    (γ : Fin (q + 1) → ℝ) (hBlocks : 2 < q + 1) (hγ : ∀ i, 1 < γ i)
    (start : PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i))))
    (z : ℕ → PiLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n i)))) :
    IsBlockRun cost coupling L γ start z ↔
      z 0 = start ∧ ∀ (k : ℕ) (i : Fin (q + 1)),
        let old := z k
        let next := z (k + 1)
        let before := mixBlocks old next i.castSucc
        let frozen := i.removeNth before.ofLp
        let c : ℝ := γ i * L i frozen
        0 < c ∧ next i ∈ Moreau.prox (cost i) c
          (old i - c⁻¹ • gradient (blockSlice coupling i frozen) (before i)) := by
  rw [isBlockRun_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦
    mem_blockStep_iff cost coupling L γ (z k) (z (k + 1))

end PALM
