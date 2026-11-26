module

public import ReasLib.Analysis.Calculus.QuadraticScaling
public import ReasLib.Optimization.LineSearch

public section

universe u

namespace LineSearch.IsExact

/-- Quadratic scaling of objective values and scalar dilation of both the base point
and direction preserve a selected exact line-search parameter. -/
theorem quadraticScale {E : Type u} [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} {x d : E} {α c : ℝ} (h : LineSearch.IsExact F x d α) (hc : c ≠ 0) :
    LineSearch.IsExact (BFGS.Scale.objective c F) (c • x) (c • d) α := by
  -- Exactness separates into feasibility and minimization on the nonnegative ray.
  rw [LineSearch.isExact_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have hline : (fun t : ℝ ↦
      BFGS.Scale.objective c F (c • x + t • (c • d))) =
      (fun r : ℝ ↦ c ^ 2 * r) ∘ (fun t : ℝ ↦ F (x + t • d)) := by
    funext t
    rw [BFGS.Scale.objective_apply]
    congr 1
    simp [smul_add, smul_smul, hc, mul_comm]
  -- Multiplication by `c ^ 2` is monotone, so it preserves the selected minimizer.
  have hmono : Monotone (fun r : ℝ ↦ c ^ 2 * r) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left hab (sq_nonneg c)
  have hmin := h.2.comp_mono hmono
  rw [← hline] at hmin
  exact hmin

end LineSearch.IsExact
