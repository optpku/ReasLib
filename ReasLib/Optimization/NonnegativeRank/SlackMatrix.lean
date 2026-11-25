module

public import ReasLib.Optimization.NonnegativeRank
public import ReasLib.Optimization.LinearProgramming

public section

open Matrix
open scoped Matrix NonnegativeRankNotation

/-- Two slack matrices that differ only by row and column permutations together with
positive row and column scalings have the same nonnegative rank. -/
theorem nonnegative_rank_slack_matrix_eq_of_scaling_reindex
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (A' : Matrix (Fin m) (Fin n) ℝ)
    (b' : Fin m → ℝ)
    (vertices' : Fin p → Fin n → ℝ)
    (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin p))
    (r : Fin m → ℝ)
    (c : Fin p → ℝ)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j)
    (hS_nonneg : 0 ≤ slack_matrix A b vertices)
    (hscaled :
      slack_matrix A' b' vertices' =
        diagonal r * (slack_matrix A b vertices).reindex σ τ * diagonal c) :
    rank₊
      ⟨slack_matrix A' b' vertices', by
        rw [hscaled]
        exact Matrix.diagonal_mul_reindex_mul_diagonal_nonneg_of_pos
          (slack_matrix A b vertices) σ τ r c hS_nonneg hr hc⟩ =
      rank₊ ⟨slack_matrix A b vertices, hS_nonneg⟩ := by
  have htransport := nonnegative_rank_eq_of_scaling_reindex
    ⟨slack_matrix A b vertices, hS_nonneg⟩ σ τ r c hr hc
  refine Eq.trans ?_ htransport
  exact congrArg nonnegative_rank (Subtype.ext hscaled)

end
