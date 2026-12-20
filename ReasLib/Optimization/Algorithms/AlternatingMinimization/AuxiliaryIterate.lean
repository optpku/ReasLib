/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme
public import ReasLib.Analysis.Calculus.Gradient.PiLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Auxiliary iterates for cyclic alternating minimization

An auxiliary iterate represents the state partway through a sweep. It takes
the blocks already visited from the next outer iterate and the remaining
blocks from the current outer iterate. The endpoint identities recover the
two outer iterates, and a single stage changes only the active block, by a
singleton block insertion.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

noncomputable section

universe u

section

variable {p : ℕ} {E : Fin p → Type u}

/-- For an outer iterate sequence in the block product, the mixed auxiliary state uses the next
iterate in blocks preceding the stage and the current iterate in all later blocks. -/
def alternating_minimization_auxiliary_iterate
    (x : ℕ → PiLp (2 : ENNReal) E) (k : ℕ) (i : Fin (p + 1)) : PiLp (2 : ENNReal) E :=
  WithLp.toLp 2 (fun j ↦ if j.castSucc < i then x (k + 1) j else x k j)

/-- The successor mixed state is the canonical partial state with the next iterate at the active
block. -/
@[simp] theorem alternating_minimization_auxiliary_iterate_succ
    (x : ℕ → PiLp (2 : ENNReal) E) (k : ℕ) (i : Fin p) :
    alternating_minimization_auxiliary_iterate x k i.succ =
      WithLp.toLp 2
        (alternating_minimization_partial_state
          (fun j ↦ x k j) (fun j ↦ x (k + 1) j) i (x (k + 1) i)) := by
  ext j
  by_cases hji : j < i
  · have hcut : j.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr (le_of_lt hji)
    change (if j.castSucc < i.succ then (x (k + 1)).ofLp j else (x k).ofLp j) =
      if j < i then (x (k + 1)).ofLp j else
        Function.update (fun j ↦ (x k).ofLp j) i ((x (k + 1)).ofLp i) j
    rw [ite_eq_left hcut, ite_eq_left hji]
  · by_cases h : j = i
    · subst j
      change (if i.castSucc < i.succ then (x (k + 1)).ofLp i else (x k).ofLp i) =
        if i < i then (x (k + 1)).ofLp i else
          Function.update (fun j ↦ (x k).ofLp j) i ((x (k + 1)).ofLp i) i
      simp
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji) (Ne.symm h)
      have hcut : ¬ j.castSucc < i.succ := by
        intro h'
        exact not_lt_of_ge (Fin.castSucc_lt_succ_iff.mp h') hij
      change (if j.castSucc < i.succ then (x (k + 1)).ofLp j else (x k).ofLp j) =
        if j < i then (x (k + 1)).ofLp j else
          Function.update (fun j ↦ (x k).ofLp j) i ((x (k + 1)).ofLp i) j
      rw [ite_eq_right hcut, ite_eq_right hji]
      simp [Function.update, h]

/-- The coordinates of a mixed auxiliary state follow its defining earlier-next/later-current rule. -/
@[simp] theorem alternating_minimization_auxiliary_iterate_apply
    (x : ℕ → PiLp (2 : ENNReal) E) (k : ℕ) (i : Fin (p + 1)) (j : Fin p) :
    alternating_minimization_auxiliary_iterate x k i j =
      if j.castSucc < i then x (k + 1) j else x k j := rfl

/-- The stage-zero mixed state is the current outer iterate. -/
@[simp] theorem alternating_minimization_auxiliary_iterate_zero
    (x : ℕ → PiLp (2 : ENNReal) E) (k : ℕ) :
    alternating_minimization_auxiliary_iterate x k 0 = x k := by
  ext j
  rw [alternating_minimization_auxiliary_iterate_apply]
  simp

/-- The final mixed state is the next outer iterate. -/
@[simp] theorem alternating_minimization_auxiliary_iterate_last
    (x : ℕ → PiLp (2 : ENNReal) E) (k : ℕ) :
    alternating_minimization_auxiliary_iterate x k (Fin.last p) = x (k + 1) := by
  ext j
  rw [alternating_minimization_auxiliary_iterate_apply]
  simp [Fin.castSucc_lt_last]

variable [∀ i, NormedAddCommGroup (E i)]

/-- Advancing one stage changes exactly the active block by the canonical singleton insertion. -/
theorem alternating_minimization_auxiliary_iterate_succ_eq_add_single
    (x : ℕ → PiLp (2 : ENNReal) E) (k : ℕ) (i : Fin p) :
    alternating_minimization_auxiliary_iterate x k i.succ =
      alternating_minimization_auxiliary_iterate x k i.castSucc +
        block_single i (x (k + 1) i - x k i) := by
  ext j
  by_cases h : j = i
  · subst j
    change (if i.castSucc < i.succ then (x (k + 1)).ofLp i else (x k).ofLp i) =
      (if i.castSucc < i.castSucc then (x (k + 1)).ofLp i else (x k).ofLp i) +
        (block_single i ((x (k + 1)).ofLp i - (x k).ofLp i)) i
    simp [block_single]
  · by_cases hji : j < i
    · have hsucc : j.castSucc < i.succ := Fin.castSucc_lt_succ_iff.mpr (le_of_lt hji)
      have hpred : j.castSucc < i.castSucc := by simpa using hji
      change (if j.castSucc < i.succ then (x (k + 1)).ofLp j else (x k).ofLp j) =
        (if j.castSucc < i.castSucc then (x (k + 1)).ofLp j else (x k).ofLp j) +
          (block_single i ((x (k + 1)).ofLp i - (x k).ofLp i)) j
      rw [ite_eq_left hsucc, ite_eq_left hpred]
      simp [block_single, h]
    · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji) (Ne.symm h)
      have hsucc : ¬ j.castSucc < i.succ := by
        intro h'
        exact not_lt_of_ge (Fin.castSucc_lt_succ_iff.mp h') hij
      have hpred : ¬ j.castSucc < i.castSucc := by
        intro h'
        exact hji (by simpa using h')
      change (if j.castSucc < i.succ then (x (k + 1)).ofLp j else (x k).ofLp j) =
        (if j.castSucc < i.castSucc then (x (k + 1)).ofLp j else (x k).ofLp j) +
          (block_single i ((x (k + 1)).ofLp i - (x k).ofLp i)) j
      rw [ite_eq_right hsucc, ite_eq_right hpred]
      simp [block_single, h]

end
end
