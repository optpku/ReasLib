module

public import Mathlib.Algebra.Order.Archimedean.Defs

public section

/-- An element of an Archimedean ordered additive monoid is nonpositive if its
natural multiples are bounded above. -/
theorem nonpos_of_forall_nsmul_le {A : Type*} [AddCommMonoid A] [LinearOrder A]
    [AddLeftStrictMono A] [Archimedean A] (a C : A) (h : ∀ n : ℕ, n • a ≤ C) :
    a ≤ 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_lt_nsmul (lt_of_not_ge ha) C
  exact (not_lt_of_ge (h n)) hn
