module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

public section

universe u

namespace ContinuousMultilinearMap

/-- The operator norm of the difference of two continuous multilinear maps on a real scalar
source equals the norm of their difference evaluated at the all-ones tuple. -/
theorem norm_sub_eq_norm_apply_one
    {r : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : (ℝ [×r]→L[ℝ] X)) :
    ‖A - B‖ = ‖(A - B) (fun _ : Fin r ↦ (1 : ℝ))‖ := by
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) X).symm.norm_map (A - B)).symm

/-- Evaluating the continuous multilinear map associated to `z` by `piFieldEquiv` at the
all-ones tuple recovers `z`. -/
theorem piFieldEquiv_apply_one
    {r : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z : X) :
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) X z)
        (fun _ : Fin r ↦ (1 : ℝ)) = z := by
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) X).symm_apply_apply z

end ContinuousMultilinearMap
