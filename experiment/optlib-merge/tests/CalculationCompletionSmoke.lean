import ReasLib
import ReasLib.Analysis.Calculus.Gradient
import ReasLib.Analysis.Calculus.LSmooth
import ReasLib.Optimization.Algorithms.GradientDescent.GradientMethod

noncomputable section
open scoped Gradient
open Topology Filter

section Generic
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {f g : E → 𝕜} {f' g' x : E} {h : 𝕜 → 𝕜} {h' : 𝕜}
variable {s : Set E} {t : Set 𝕜} {L : Filter E} {L' : Filter 𝕜}

-- Build a composite objective from multiplication and translation within a set.
example (hf : HasGradientWithinAt f f' s x) (hg : HasGradientWithinAt g g' s x)
    (c : 𝕜) (hh : HasGradientAt h h' (f x * g x + c)) :
    HasGradientWithinAt (h ∘ (fun y ↦ f y * g y + c))
      (h' • ((starRingEnd 𝕜) (f x) • g' + (starRingEnd 𝕜) (g x) • f')) s x :=
  HasGradientAt.comp_hasGradientWithinAt (f := fun y ↦ f y * g y + c)
    hh ((hf.mul hg).add_const c)

-- The inner and outer domain restrictions are both used.
example (hh : HasGradientWithinAt h h' t (f x))
    (hf : HasGradientWithinAt f f' s x) (hst : Set.MapsTo f s t) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ c • h (f y)) ((starRingEnd 𝕜) c • (h' • f')) s x :=
  (hh.comp hf hst).const_smul c

-- Tendsto suffices: there is no additional MapsTo or membership assumption.
example (hh : HasGradientWithinAt h h' t (f x))
    (hf : HasGradientWithinAt f f' s x) (hst : Tendsto f (𝓝[s] x) (𝓝[t] f x)) :
    HasGradientWithinAt (h ∘ f) (h' • f') s x :=
  HasGradientAtFilter.comp hh hf hst

-- Compose along arbitrary filters, then combine with the additive API.
example (hh : HasGradientAtFilter h h' (f x) L')
    (hf : HasGradientAtFilter f f' x L) (hL : Tendsto f L L')
    (hg : HasGradientAtFilter g g' x L) :
    HasGradientAtFilter (fun y ↦ h (f y) - g y) (h' • f' - g') x L :=
  (hh.comp hf hL).sub hg
end Generic

-- At i, the complex gradient of z² is -2i rather than 2i.
example : ∇ (fun z : ℂ ↦ z * z) Complex.I = -(2 * Complex.I) := by
  rw [gradient_fun_mul differentiableAt_id differentiableAt_id]
  simp [gradient_eq_deriv, smul_eq_mul, two_mul]

-- Multiplying by i twice gives gradient -1; both conjugations matter.
example (x : ℂ) : ∇ ((fun z : ℂ ↦ Complex.I * z) ∘ (fun z ↦ Complex.I * z)) x = -1 := by
  have hgrad (y : ℂ) : HasGradientAt (fun z : ℂ ↦ Complex.I * z) (-Complex.I) y := by
    have hid : HasGradientAt (fun z : ℂ ↦ z) (1 : ℂ) y := by
      simpa using (hasDerivAt_id y).hasGradientAt
    simpa [smul_eq_mul] using hid.const_mul Complex.I
  simpa [smul_eq_mul] using ((hgrad (Complex.I * x)).comp (hgrad x)).gradient

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → ℝ} {x : E}

-- The generic and main's pre-existing real product formulas agree in summand order.
example (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    g x • ∇ f x + f x • ∇ g x = f x • ∇ g x + g x • ∇ f x :=
  (gradient_mul hf hg).symm.trans (gradient_fun_mul hf hg)

-- A compositional gradient is usable directly by the existing algorithm interface.
example [FiniteDimensional ℝ E] (hf : ∀ x, DifferentiableAt ℝ f x)
    {h : ℝ → ℝ} (hh : ∀ y, DifferentiableAt ℝ h y)
    (t : ℕ → ℝ) (x0 : E) (k : ℕ) :
    gradient_method (h ∘ f) t x0 (k + 1) = gradient_method (h ∘ f) t x0 k -
      t k • (∇ h (f (gradient_method (h ∘ f) t x0 k)) •
        ∇ f (gradient_method (h ∘ f) t x0 k)) := by
  rw [gradient_method_succ, gradient_comp (hh _) (hf _)]
end Real
