module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import ReasLib.Analysis.Calculus.FDeriv.Estimates

open scoped Manifold

namespace ContMDiffMap

universe u v

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the Jacobian of a smooth map is `L`-Lipschitz on a convex set `𝓕`, then for
`x, y ∈ 𝓕` the first-order Taylor remainder is bounded by `(L / 2) * ‖y - x‖ ^ 2`. -/
public theorem jacobian_lipschitz_taylor_remainder_le
    (problem : C^⊤⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯)
    {𝓕 : Set E} {L : NNReal}
    (h𝓕 : Convex ℝ 𝓕)
    (h_jacobian_lipschitz : LipschitzOnWith L (fderiv ℝ problem) 𝓕)
    (x y : E) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    ‖problem y - problem x - fderiv ℝ problem x (y - x)‖ ≤
      ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  -- Convexity keeps the affine segment in `𝓕`, where integrating the linear
  -- speed bound of the corrected remainder gives the factor `1 / 2`.
  exact norm_sub_sub_fderiv_le_of_lipschitzOnWith problem L 𝓕 x y
    (fun _ _ ↦ (problem.contMDiff.contDiff.differentiable (by simp)).differentiableAt)
    h_jacobian_lipschitz (h𝓕.segment_subset hx hy)

end ContMDiffMap
