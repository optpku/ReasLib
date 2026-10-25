import ReasLib.Analysis.Convex.Optimality
import ReasLib.Analysis.Calculus.Gradient.Quadratic

noncomputable section
open Set InnerProductSpace

-- A single stationary gradient suffices; no global gradient field is supplied.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : E} (hc : ConvexOn ℝ univ f) (hd : HasGradientAt f 0 x) :
    ∀ y, f x ≤ f y := by
  have hmin := (hc.isMinOn_univ_iff_fderiv_eq_zero hd.differentiableAt).mpr
    (by rw [hd.hasFDerivAt.fderiv]; simp)
  exact fun y ↦ hmin (mem_univ y)

-- An unconstrained optimum remains minimal on every constraint subset.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {s : Set E} (hc : ConvexOn ℝ univ f)
    (hd : HasFDerivAt f (0 : E →L[ℝ] ℝ) x) : IsMinOn f s x := by
  have hmin := (hc.isMinOn_univ_iff_fderiv_eq_zero hd.differentiableAt).mpr hd.fderiv
  exact fun y _ ↦ hmin (mem_univ y)

-- Fermat applies to a local minimum without convexity or derivative continuity.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x g : E} (hmin : IsLocalMin f x) (hd : HasGradientAt f g x) : g = 0 := by
  apply (toDual ℝ E).injective
  simpa using hmin.hasFDerivAt_eq_zero hd.hasFDerivAt

-- A concrete quadratic tests the canonical derivative at its center.
example {a : ℝ} : IsMinOn (fun x : ℝ ↦ (x - a) ^ 2) univ a := by
  have hc : ConvexOn ℝ univ (fun x : ℝ ↦ (x - a) ^ 2) := by
    apply convexOn_of_forall_linear_support (g := fun x ↦ (2 * (x - a)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) convex_univ
    intro x _ y _
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    nlinarith [sq_nonneg (y - x)]
  have hd : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) 0 a := by
    convert ((hasDerivAt_id a).sub_const a).pow 2 using 1 <;> simp
  exact (hc.isMinOn_univ_iff_fderiv_eq_zero hd.differentiableAt).mpr
    (by simpa using hd.hasFDerivAt.fderiv)
