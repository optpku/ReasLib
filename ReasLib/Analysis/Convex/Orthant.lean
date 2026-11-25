module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Order.PositiveOrthant

@[expose] public section

/-- The nonnegative orthant is closed under addition. -/
lemma nonnegativeOrthant_add_mem (n : Nat) :
    ∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ y ∈ Set.Ici (0 : Fin n → ℝ), x + y ∈ Set.Ici (0 : Fin n → ℝ) := by
  intro x hx y hy
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply] at hx hy ⊢
  intro i
  exact add_nonneg (hx i) (hy i)

/-- The nonnegative orthant is closed under positive scalar multiplication. -/
lemma nonnegativeOrthant_pos_smul_mem (n : Nat) :
    ∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ t : Real, 0 < t → t • x ∈ Set.Ici (0 : Fin n → ℝ) := by
  intro x hx t ht
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply] at hx ⊢
  intro i
  have : 0 ≤ t * x i := mul_nonneg (le_of_lt ht) (hx i)
  simpa [smul_eq_mul] using this

/-- The positive orthant is closed under addition. -/
lemma positiveOrthant_add_mem (n : Nat) :
    ∀ x ∈ positiveOrthant n, ∀ y ∈ positiveOrthant n, x + y ∈ positiveOrthant n := by
  intro x hx y hy
  simp only [mem_positiveOrthant_iff] at hx hy ⊢
  intro i
  exact add_pos (hx i) (hy i)

/-- The positive orthant is closed under positive scalar multiplication. -/
lemma positiveOrthant_pos_smul_mem (n : Nat) :
    ∀ x ∈ positiveOrthant n, ∀ t : Real, 0 < t → t • x ∈ positiveOrthant n := by
  intro x hx t ht
  simp only [mem_positiveOrthant_iff] at hx ⊢
  intro i
  have : 0 < t * x i := mul_pos ht (hx i)
  simpa [smul_eq_mul] using this

/-- The non-negative orthant and the positive orthant of `Real^n`
are convex cones. -/
theorem orthants_isConvexCone (n : Nat) :
    IsConvexCone n (Set.Ici (0 : Fin n → ℝ)) ∧ IsConvexCone n (positiveOrthant n) := by
  refine ⟨?_, ?_⟩
  · refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (Set.Ici (0 : Fin n → ℝ))).2 ?_
    exact ⟨nonnegativeOrthant_add_mem n, nonnegativeOrthant_pos_smul_mem n⟩
  · refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (positiveOrthant n)).2 ?_
    exact ⟨positiveOrthant_add_mem n, positiveOrthant_pos_smul_mem n⟩
