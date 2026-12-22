/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.SuccPred.Fin

set_option autoImplicit false

namespace DifferentialGeometry.Topology.SphereSeparation

def eraseLastPermutation {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv (Fin.last n)).trans <|
    ((σ.subtypeEquiv fun x => by
      exact not_congr σ.injective.eq_iff.symm)).trans
      (finSuccAboveEquiv (σ (Fin.last n))).symm

@[simp]
theorem succAbove_eraseLastPermutation {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (σ (Fin.last n)).succAbove (eraseLastPermutation σ i) =
      σ i.castSucc := by
  change ((finSuccAboveEquiv (σ (Fin.last n)))
    ((finSuccAboveEquiv (σ (Fin.last n))).symm
      ((σ.subtypeEquiv fun x => by
        exact not_congr σ.injective.eq_iff.symm)
        (finSuccAboveEquiv (Fin.last n) i)))).1 = _
  rw [Equiv.apply_symm_apply]
  change σ ((finSuccAboveEquiv (Fin.last n) i).1) = σ i.castSucc
  rw [finSuccAboveEquiv_apply]
  simp only [Fin.succAbove_last_apply]


def extendLastPermutation {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  τ.extendDomain Fin.castSuccEmb.toEquivRange

@[simp]
theorem extendLastPermutation_apply_castSucc {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendLastPermutation τ i.castSucc = (τ i).castSucc := by
  change extendLastPermutation τ (Fin.castSuccEmb.toEquivRange i).1 =
    (Fin.castSuccEmb.toEquivRange (τ i)).1
  exact Equiv.Perm.extendDomain_apply_image τ Fin.castSuccEmb.toEquivRange i

@[simp]
theorem extendLastPermutation_apply_last {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    extendLastPermutation τ (Fin.last n) = Fin.last n := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

@[simp]
theorem sign_extendLastPermutation {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (extendLastPermutation τ) = Equiv.Perm.sign τ := by
  exact Equiv.Perm.sign_extendDomain _ _

theorem extendLast_eraseLast_trans_cycleIcc {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    (extendLastPermutation (eraseLastPermutation σ)).trans
        (Fin.cycleIcc (σ (Fin.last n)) (Fin.last n)) = σ := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Equiv.trans_apply, extendLastPermutation_apply_last]
    exact Fin.cycleIcc_of_last (Fin.le_last _)
  · simp only [Equiv.trans_apply, extendLastPermutation_apply_castSucc]
    calc
      Fin.cycleIcc (σ (Fin.last n)) (Fin.last n)
          ((eraseLastPermutation σ j).castSucc) =
          (σ (Fin.last n)).succAbove (eraseLastPermutation σ j) := by
            simpa [Function.comp_apply] using congrFun
              (Fin.cycleIcc_comp_succAbove
                (σ (Fin.last n)) (Fin.last n) (Fin.le_last _))
              (eraseLastPermutation σ j)
      _ = σ j.castSucc := succAbove_eraseLastPermutation σ j

theorem sign_eq_sign_eraseLastPermutation_mul {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm.sign σ =
      Equiv.Perm.sign (eraseLastPermutation σ) *
        (-1 : ℤˣ) ^ ((Fin.last n : ℕ) - (σ (Fin.last n) : ℕ)) := by
  have hsign := congrArg Equiv.Perm.sign
    (extendLast_eraseLast_trans_cycleIcc σ)
  rw [Equiv.Perm.sign_trans, sign_extendLastPermutation,
    Fin.sign_cycleIcc_of_le (Fin.le_last _)] at hsign
  calc
    Equiv.Perm.sign σ =
        (-1 : ℤˣ) ^ ((Fin.last n : ℕ) - (σ (Fin.last n) : ℕ)) *
          Equiv.Perm.sign (eraseLastPermutation σ) := hsign.symm
    _ = _ := mul_comm _ _

/-- An adjacent transposition preserves every prefix except the one separating the pair. -/
theorem adjacent_swap_le_iff_of_ne {n : ℕ}
    (i : Fin (n + 1)) (k a : Fin (n + 2)) (hk : k ≠ i.castSucc) :
    Equiv.swap i.castSucc i.succ a ≤ k ↔ a ≤ k := by
  have hs : i.succ ≤ k ↔ i.castSucc ≤ k := by
    refine ⟨(Fin.castSucc_le_succ i).trans, fun h => ?_⟩
    simpa only [Fin.orderSucc_castSucc] using
      Order.succ_le_of_lt (lt_of_le_of_ne h hk.symm)
  rw [Equiv.swap_apply_def]
  split_ifs with h h
  · subst a
    exact hs
  · subst a
    exact hs.symm
  · rfl

end DifferentialGeometry.Topology.SphereSeparation
