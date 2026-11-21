module

public import Mathlib.Analysis.Convex.Gauge

@[expose] public section

open scoped Pointwise

variable {p : ℕ}

/-- If a set in `Fin p → ℝ` contains the origin in its interior, every point is
contained in a positive scalar multiple of the set. -/
theorem exists_pos_smul_mem_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_zero : (0 : Fin p → ℝ) ∈ interior K) (r : Fin p → ℝ) :
    ∃ t : ℝ, 0 < t ∧ r ∈ t • K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  have hK_abs : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  have hK_nonempty : {t : ℝ | 0 < t ∧ r ∈ t • K}.Nonempty := hK_abs.gauge_set_nonempty
  simpa [Set.nonempty_def] using hK_nonempty

/-- For a convex set containing the origin in its interior, its gauge is less
than one exactly at the points of the set's interior. -/
theorem gauge_lt_one_iff_mem_interior_of_convex_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_convex : Convex ℝ K)
    (hK_zero : (0 : Fin p → ℝ) ∈ interior K) {r : Fin p → ℝ} :
    gauge K r < 1 ↔ r ∈ interior K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  rw [gauge_lt_one_iff_mem_interior hK_convex hK_nhds]

/-- For a closed convex set containing the origin in its interior, its gauge is
at most one exactly at the points of the set. -/
theorem gauge_le_one_iff_mem_of_isClosed_of_convex_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_zero : (0 : Fin p → ℝ) ∈ interior K) {r : Fin p → ℝ} :
    gauge K r ≤ 1 ↔ r ∈ K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  rw [gauge_le_one_iff_mem_closure hK_convex hK_nhds, hK_closed.closure_eq]
