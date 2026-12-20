/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-! # Prefix replacement in dependent ℓ² products -/

public section

namespace PALM

universe u

variable {p : ℕ} {Block : Fin p → Type u}

/-- Take the first `cut.val` blocks from `next` and the remaining blocks
from `old`. -/
@[expose]
def mixBlocks (old next : PiLp 2 Block) (cut : Fin (p + 1)) : PiLp 2 Block :=
  WithLp.toLp 2 ((Finset.univ.filter (fun j : Fin p ↦ j.val < cut.val)).piecewise
    next.ofLp old.ofLp)

/-- A block comes from `next` exactly when its zero-based index
is below the cut. -/
theorem mixBlocks_apply (old next : PiLp 2 Block) (cut : Fin (p + 1)) (j : Fin p) :
    mixBlocks old next cut j = if j.val < cut.val then next j else old j := by
  -- A coordinate is in the filtered prefix exactly when it is below the cut.
  simp only [mixBlocks, PiLp.toLp_apply, Finset.piecewise, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The zero cut keeps every block of `old`. -/
theorem mixBlocks_zero (old next : PiLp 2 Block) : mixBlocks old next 0 = old := by
  -- No coordinate lies below the zero cut, so every block is unchanged.
  ext j
  simp only [mixBlocks_apply, Fin.val_zero, Nat.not_lt_zero, ite_false]

/-- The full cut takes every block from `next`. -/
theorem mixBlocks_last (old next : PiLp 2 Block) : mixBlocks old next (Fin.last p) = next := by
  -- Every coordinate lies below the full cut by its `Fin p` bound.
  ext j
  simp only [mixBlocks_apply, Fin.val_last, j.isLt, ite_true]

/-- Just before updating `i`, its block is still old. -/
theorem mixBlocks_castSucc_apply_self {p : ℕ} {E : Fin (p + 1) → Type*} (old next : PiLp 2 E)
    (i : Fin (p + 1)) : mixBlocks old next i.castSucc i = old i := by
  -- The strict prefix does not contain its endpoint.
  rw [mixBlocks_apply, Fin.val_castSucc, ite_eq_right (lt_irrefl _)]

/-- The next cut replaces exactly the active block. -/
theorem mixBlocks_succ_eq_insertNth {p : ℕ} {E : Fin (p + 1) → Type*} (old next : PiLp 2 E)
    (i : Fin (p + 1)) : mixBlocks old next i.succ = WithLp.toLp 2
      (i.insertNth (next i) (i.removeNth (mixBlocks old next i.castSucc).ofLp)) := by
  -- Only the active index changes sides of the prefix test.
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, Fin.insertNth_removeNth]
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, mixBlocks_apply, Fin.val_succ,
      Nat.lt_succ_self, ite_true]
  · have hcut : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
      have hval : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [Function.update_of_ne hj, mixBlocks_apply, hcut]

/-- A cut is at most the full sweep length from `next`. -/
theorem norm_sub_mixBlocks_le {p : ℕ} {E : Fin p → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (old next : PiLp 2 E) (cut : Fin (p + 1)) :
    ‖next - mixBlocks old next cut‖ ≤ ‖next - old‖ := by
  -- Each coordinate difference is either zero or the endpoint difference.
  have hsq : ‖next - mixBlocks old next cut‖ ^ 2 ≤ ‖next - old‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 E, PiLp.norm_sq_eq_of_L2 E]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, mixBlocks_apply]
    split
    · rw [sub_self, norm_zero, zero_pow (Nat.succ_ne_zero 1)]
      exact sq_nonneg _
    · exact le_rfl
  nlinarith [norm_nonneg (next - mixBlocks old next cut), norm_nonneg (next - old)]

end PALM
