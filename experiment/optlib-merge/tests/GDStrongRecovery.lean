import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescentStrongConvex
import ReasLib.Analysis.Calculus.LSmooth.StrongConvex
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import experiment.«optlib-merge».tests.GDDataRecovery
noncomputable section
set_option linter.unusedVariables false
open Set InnerProductSpace
namespace OptlibRecovery.GDStrong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {m : ℝ} {f' : E → E} {xm x₀ : E} {x y : E} {l : NNReal}

theorem Strong_convex_Lipschitz_smooth (hsc: StrongConvexOn univ m f) (mp : m > 0)
    (hf : ∀ x, HasGradientAt f (f' x) x) (h₂ : LipschitzWith l f') (hl : l > (0 : ℝ)):
    inner ℝ (f' x - f' y) (x - y) ≥ m * l / (m + l) * ‖x - y‖ ^ 2
    + 1 / (m + l) * ‖f' x - f' y‖ ^ 2 := by
  have hsmooth := OptlibRecovery.GD.smooth_of_field hf h₂
  have hg : gradient f = f' := gradient_eq hf
  simpa only [hg] using hsmooth.strongConvex_gradient_pairing hsc mp hl x y

lemma lipschitz_derivxm_eq_zero (h₁ : ∀ x : E, HasGradientAt f (f' x) x)
    (h₂ : LipschitzWith l f') (min: IsMinOn f Set.univ xm) (hl: l > (0 : ℝ)) : f' xm = 0 := by
  have hz := (min.isLocalMin (by simp)).hasFDerivAt_eq_zero (h₁ xm).hasFDerivAt
  exact (toDual ℝ E).injective (by simpa using hz)

variable {alg : OptlibRecovery.GD.Gradient_Descent_fix_stepsize f f' x₀}

lemma gradient_method_strong_convex (hm : m > 0) (min : IsMinOn f univ xm)
    (step₂ : alg.a ≤ 2 / (m + alg.l)) (hsc: StrongConvexOn univ m f) :
    ∀ k : ℕ , ‖alg.x k - xm‖ ^ 2 ≤ (1 - alg.a *
    (2 * m * alg.l / (m + alg.l))) ^ k * ‖x₀ - xm‖ ^ 2 := by
  intro k
  have hsmooth := OptlibRecovery.GD.smooth_of_field alg.diff alg.smooth
  have hg : gradient f = f' := gradient_eq alg.diff
  have hz : gradient f xm = 0 := by
    rw [hg]
    exact lipschitz_derivxm_eq_zero alg.diff alg.smooth min alg.hl
  have hr := hsmooth.strongConvex_gradient_descent_rate hsc hm alg.hl alg.step₁.le step₂
    (x := alg.x) (fun i ↦ by simpa only [hg] using alg.update i) hz k
  simpa only [alg.initial] using hr

end OptlibRecovery.GDStrong
