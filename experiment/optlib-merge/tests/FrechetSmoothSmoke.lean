import ReasLib
import Mathlib.Analysis.Calculus.Deriv.Abs
import experiment.«optlib-merge».tests.FrechetSmoothRecovery
noncomputable section
open Set Filter Topology
-- Pointwise data on a general real normed space gives both signed supports and a singleton.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} {p : StrongDual ℝ E} (hf : HasFDerivAt f p x) :
    frechetSubdifferentialAt f x = {p} ∧
      p ∈ frechetSubdifferentialAt f x ∧ -p ∈ frechetSubdifferentialAt (-f) x :=
  ⟨hf.frechetSubdifferentialAt_eq_singleton, hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hf⟩
-- The perturbation has a kink at1,but only its derivative at0 is needed.
example {f : ℝ → ℝ} {q : StrongDual ℝ ℝ}
    (hq : q ∈ frechetSubdifferentialAt (fun t => f t+|t-1|) 0) :
    q+ContinuousLinearMap.id ℝ ℝ ∈ frechetSubdifferentialAt f 0 := by
  have hg : HasFDerivAt (fun t : ℝ => |t-1|) (-ContinuousLinearMap.id ℝ ℝ) 0 := by
    apply hasFDerivAt_iff_hasDerivAt.mpr
    simpa using (hasDerivAt_abs_neg (x := (0 : ℝ)-1) (by norm_num)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).sub_const 1)
  simpa only [sub_neg_eq_add] using hg.mem_frechetSubdifferentialAt_add_iff.mp hq
-- The original set statement composes with the earlier shared quadratic-gradient interface.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a x : E) : OptlibRecovery.Frechet.f_subdifferential (fun y => (1/2 : ℝ)*‖y-a‖^2) x = {x-a} := by
  have hg : HasGradientAt (fun y : E => (1/2 : ℝ)*‖y-a‖^2) (x-a) x := by
    convert hasGradientAt_const_mul_norm_sub_sq (1/2) a x using 1
    norm_num
  exact OptlibRecovery.Frechet.f_subdiff_gradiant _ (fun y => y-a) x hg
