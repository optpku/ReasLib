module

public import ReasLib.Analysis.Calculus.LineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bilinear Hessian of a convex twice continuously differentiable real-valued function on a
real inner product space is positive semidefinite at every point. -/
lemma ConvexOn.bilinearIteratedFDerivTwo_isPosSemidef
    {f : E → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : E) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  have hsymm : (bilinearIteratedFDerivTwo ℝ f x).IsSymm := by
    refine ⟨fun v w ↦ ?_⟩
    simpa [bilinearIteratedFDerivTwo] using
      (hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))).eq v w
  refine ⟨hsymm, ?_⟩
  refine ⟨fun v ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap (x - v) (x + v) t)
  have hφ : ContDiff ℝ 2 φ := by
    simpa [φ, AffineMap.lineMap_apply_module'] using
      (show ContDiff ℝ 2 (fun t : ℝ ↦ f (t • ((x + v) - (x - v)) + (x - v))) from by
        fun_prop)
  have hconvexφ : ConvexOn ℝ Set.univ φ := by
    simpa [φ] using! hconvex.comp_affineMap (AffineMap.lineMap (x - v) (x + v))
  have hmono : Monotone (deriv φ) := by
    simpa using
      (hconvexφ.monotoneOn_deriv fun t ht ↦ (hφ.differentiable (by norm_num)) t)
  have hsecondNonneg : 0 ≤ iteratedDeriv 2 φ (1 / 2 : ℝ) := by
    have hderivNonneg : 0 ≤ deriv (deriv φ) (1 / 2 : ℝ) := by
      exact ((hφ.differentiable_deriv_two (1 / 2 : ℝ)).hasDerivAt).nonneg_of_monotone hmono
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hderivNonneg
  have hscaled :
      0 ≤ 4 * bilinearIteratedFDerivTwo ℝ f x v v := by
    rw [← hf.iteratedDeriv_two_comp_centered_lineMap x v]
    simpa [φ] using hsecondNonneg
  nlinarith

/-- The bilinear Hessian of a convex twice continuously differentiable function on real Euclidean
space is positive semidefinite at every point. -/
lemma hessianBilinear_isPosSemidef
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  exact hconvex.bilinearIteratedFDerivTwo_isPosSemidef hf x
