module

public import Mathlib.Order.Iterate

open Function

public section

namespace Monotone

/-- A `1`-indexed sequence whose successor terms are bounded by a monotone endomap is bounded by
the corresponding iterates of that endomap. -/
theorem seq_le_iterate_of_succ
    {α : Type*} [Preorder α] {f : α → α} (hf : Monotone f)
    {x : α} {s : ℕ → α}
    (h1 : s 1 ≤ f x)
    (hs : ∀ n : ℕ, 1 ≤ n → s (n + 1) ≤ f (s n))
    {n : ℕ}
    (hn : 1 ≤ n) :
    s n ≤ (f^[n]) x := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  let x' : ℕ → α := fun m ↦ s (m + 1)
  let y' : ℕ → α := fun m ↦ (f^[m]) (f x)
  have h0 : x' 0 ≤ y' 0 := by
    simpa [x', y'] using h1
  have hx : ∀ m < k, x' (m + 1) ≤ f (x' m) := by
    intro m hm
    simpa [x', Nat.add_assoc] using hs (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hy : ∀ m < k, f (y' m) ≤ y' (m + 1) := by
    intro m hm
    simp [y', Function.iterate_succ_apply']
  simpa [x', y', Function.iterate_succ_apply, Nat.add_comm] using hf.seq_le_seq k h0 hx hy

end Monotone

end
