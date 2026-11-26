module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Order.Filter.Extr

public section

noncomputable section

universe u v w

namespace ContinuousLinearMap

variable {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w}

variable [NormedField 𝕜]
variable [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
variable [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]

/-- The residual objective `‖K f - g‖` for the least-squares problem `K f = g`. -/
@[expose] def leastSquaresObjective (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) : ℝ :=
  ‖K f - g‖

/-- Evaluating the least-squares objective at `f` gives the residual norm `‖K f - g‖`. -/
theorem leastSquaresObjective_apply (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) :
    K.leastSquaresObjective g f = ‖K f - g‖ := by
  simp [leastSquaresObjective]

/-- A vector `f` is a least-squares solution of `K f = g` when it minimizes the residual norm on
all of `H₁`. -/
@[expose] def IsLeastSquaresSolution (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) : Prop :=
  IsMinOn (K.leastSquaresObjective g) Set.univ f

/-- A candidate is a least-squares solution exactly when its residual norm is at most that
of every candidate in the domain. -/
theorem isLeastSquaresSolution_iff (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) :
    K.IsLeastSquaresSolution g f ↔ ∀ h : H₁, ‖K f - g‖ ≤ ‖K h - g‖ := by
  rw [IsLeastSquaresSolution, isMinOn_iff]
  simp [leastSquaresObjective_apply]

/-- Minimizing the squared residual recovers the same least-squares predicate as minimizing the
residual norm itself. -/
theorem isMinOn_residualNormSq_iff_isLeastSquaresSolution
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) :
    IsMinOn (fun h : H₁ ↦ ‖K h - g‖ ^ 2) Set.univ f ↔ K.IsLeastSquaresSolution g f := by
  rw [IsLeastSquaresSolution, isMinOn_iff, isMinOn_iff]
  simp_rw [leastSquaresObjective_apply]
  constructor
  · intro h x hx
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h x hx)
  · intro h x hx
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (h x hx)

/-- A vector `f` is a least-squares minimum-norm solution for `K f = g` when it is a
least-squares solution and has minimal norm among all least-squares solutions. -/
structure IsLeastSquaresMinimumNormSolution
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) : Prop where
  /-- A least-squares minimum-norm solution is, in particular, a least-squares solution. -/
  leastSquares : K.IsLeastSquaresSolution g f
  /-- Among least-squares solutions, a least-squares minimum-norm solution has minimal norm. -/
  norm_le : ∀ h : H₁, K.IsLeastSquaresSolution g h → ‖f‖ ≤ ‖h‖

namespace IsLeastSquaresMinimumNormSolution

set_option linter.defProp false in
/-- Constructs evidence that `f` is a least-squares minimum-norm solution from evidence that
`f` is a least-squares solution and its norm is at most that of every least-squares solution. -/
def ofLeastSquaresAndNormLE
    {K : H₁ →L[𝕜] H₂} {g : H₂} {f : H₁}
    (hLeastSquares : K.IsLeastSquaresSolution g f)
    (hNormLE : ∀ h : H₁, K.IsLeastSquaresSolution g h → ‖f‖ ≤ ‖h‖) :
    K.IsLeastSquaresMinimumNormSolution g f :=
  ⟨hLeastSquares, hNormLE⟩

end IsLeastSquaresMinimumNormSolution

/-- A candidate is a least-squares minimum-norm solution exactly when it minimizes the residual
norm and has minimal norm among the residual minimizers. -/
theorem isLeastSquaresMinimumNormSolution_iff
    (K : H₁ →L[𝕜] H₂) (g : H₂) (f : H₁) :
    K.IsLeastSquaresMinimumNormSolution g f ↔
      K.IsLeastSquaresSolution g f ∧
        ∀ h : H₁, K.IsLeastSquaresSolution g h → ‖f‖ ≤ ‖h‖ := by
  constructor
  · intro hf
    exact ⟨hf.leastSquares, hf.norm_le⟩
  · rintro ⟨hf, hnorm⟩
    exact ⟨hf, hnorm⟩

end ContinuousLinearMap
