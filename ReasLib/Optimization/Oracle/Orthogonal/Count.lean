/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Adaptive
public import ReasLib.Optimization.Oracle.Orthogonal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting exact replies while the memory fills
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {m n j d T : ℕ}

/-- The first block has size n. Every later one reserves only the directions
that are known by then and still influence the candidate function. -/
def capacity (m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => capacity m n j + (n - min m j)

theorem capacity_next (hn : m < n) (j : ℕ) :
    capacity m n j < capacity m n (j+1) ∧ min m j + (capacity m n (j+1) - capacity m n j) = n := by
  rw [capacity]
  omega

theorem capacity_count (hn : m < n) (T : ℕ) :
    ∃ d : ℕ, capacity m n d ≤ T ∧ T < capacity m n (d+1) := by
  have hex : ∃ d, T < capacity m n (d+1) := by
    have h (j : ℕ) : j ≤ capacity m n j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => exact ih.trans_lt (capacity_next hn j).1
    exact ⟨T, h (T+1)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases hz : Nat.find hex = 0
  · rw [hz, capacity]; omega
  have h := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex), not_lt] at h

theorem capacity_early (hn : m < n) (hj : j ≤ m+1) :
    2 * capacity m n j + j * (j-1) = 2 * j * n := by
  induction j with
  | zero => simp [capacity]
  | succ j ih =>
    have h := ih (by omega)
    rw [capacity, Nat.add_sub_cancel, Nat.min_eq_right (by omega : j ≤ m)]
    have he : j * (j-1) + j = j * j := by
      cases j with
      | zero => simp
      | succ j => simp only [Nat.succ_sub_one]; ring
    rw [Nat.mul_add, Nat.mul_sub, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega

theorem slots_late (hn : 11 < n) (hj : 11 ≤ j) : capacity 11 n j = j * (n-11) + 66 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h := capacity_early hn (show 11 ≤ 11+1 by omega)
    omega
  | succ j hj ih =>
    rw [capacity, ih, Nat.min_eq_left hj, Nat.succ_mul]
    omega

theorem Accurate.short_price (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : m < Fintype.card ι) (hd : d ≤ m)
    (ht : T < capacity m (Fintype.card ι) (d+1)) (h : Accurate p R M ε T) :
    M*R ≤ ε * Real.sqrt (Fintype.card ι) * (2*(2:ℝ)^d - 1) := by
  have hc (j : ℕ) (hj : j ≤ d) : capacity m (Fintype.card ι) j < capacity m (Fintype.card ι) (j+1) ∧
      min d j + (capacity m (Fintype.card ι) (j+1)-capacity m (Fintype.card ι) j) + 1 ≤ Fintype.card ι + 1 := by
    have := capacity_next hn j
    omega
  have he := (Finite.plan d).price_at p hr hm (capacity m _) (by norm_num) rfl hc ht h
    (Finite.size_pos d) (Or.inr (by simp [Finite.plan]))
  rw [← Finite.size_sq d, sq]
  simpa only [Finite.plan, Nat.cast_one, Real.sqrt_one, mul_one] using he

theorem Accurate.adaptive_price (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 11 < Fintype.card ι) (he : 0 < ε)
    (ht : T < capacity 11 (Fintype.card ι) (d+1)) (h : Accurate p R M ε T) :
    M*R*0.92 ≤ ε * Real.sqrt (Fintype.card ι) * ((9/4 * 1.4563) * (125000/57591 : ℝ)^d) := by
  have hc (j : ℕ) (_hj : j ≤ d) : capacity 11 (Fintype.card ι) j < capacity 11 (Fintype.card ι) (j+1) ∧
      min 11 j + (capacity 11 (Fintype.card ι) (j+1)-capacity 11 (Fintype.card ι) j) + 1 ≤ Fintype.card ι + 1 := by
    have := capacity_next hn j
    omega
  have hv := (Adaptive.plan d).price_at p hr hm (capacity 11 _) (by norm_num) rfl hc ht h
    (Adaptive.radius_pos d) (Or.inr (by simp [Adaptive.plan]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Adaptive.cost d)
    (by positivity : 0 ≤ ε * Real.sqrt (Fintype.card ι)))
  simpa only [Adaptive.plan, Nat.cast_one, Real.sqrt_one, mul_one] using hv

end ValueAdversary.Orthogonal
