import ReasLib
import ReasLib.Analysis.Calculus.Gradient
import ReasLib.Analysis.Calculus.LSmooth
import ReasLib.Optimization.Algorithms.GradientDescent.GradientMethod

noncomputable section
open scoped Gradient

section Generic
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {f g : E → 𝕜} {f' g' x : E} {L : Filter E} {s : Set E}

example (hf : HasGradientAtFilter f f' x L) (hg : HasGradientAtFilter g g' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y ↦ c • (f y + g y)) ((starRingEnd 𝕜) c • (f' + g')) x L :=
  (hf.add hg).const_smul c

example (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ (f y * c) + c) ((starRingEnd 𝕜) c • f') s x :=
  (hf.mul_const c).add_const c
end Generic

-- A complex scalar must be conjugated; a real-only port cannot pass this check.
example {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) :
    ∇ (fun y ↦ Complex.I * f y) x = (-Complex.I) • ∇ f x := by
  simpa using gradient_const_mul hf Complex.I

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → ℝ} {x : E}

example (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    ∇ (fun y ↦ f y * c) x = c • ∇ f x :=
  gradient_mul_const hf c

-- Use main's existing product rule, preserving its public name and summand order.
example (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (c : ℝ) :
    ∇ (fun y ↦ (c * f y) * g y) x =
      g x • (c • ∇ f x) + (c * f x) • ∇ g x := by
  simpa only [gradient_const_mul hf c, starRingEnd_apply, star_trivial] using
    (gradient_mul (hf.const_mul c) hg)

example {D : Set E} {L : NNReal} (hf : is_l_smooth_on f D L) (hx : x ∈ D) (c : ℝ) :
    ∇ (fun y ↦ c * f y) x = c • ∇ f x :=
  gradient_const_mul (hf.1 x hx) c

example [FiniteDimensional ℝ E] (hf : ∀ x, DifferentiableAt ℝ f x)
    (c : ℝ) (t : ℕ → ℝ) (x0 : E) (k : ℕ) :
    gradient_method (fun y ↦ c * f y) t x0 (k + 1) =
      gradient_method (fun y ↦ c * f y) t x0 k -
        t k • (c • ∇ f (gradient_method (fun y ↦ c * f y) t x0 k)) := by
  rw [gradient_method_succ]
  simp only [gradient_const_mul (hf _) c, starRingEnd_apply, star_trivial]
end Real
