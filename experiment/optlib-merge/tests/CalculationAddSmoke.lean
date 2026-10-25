import ReasLib
import ReasLib.Optimization.Algorithms.MirrorDescent.NonEuclideanGradientMethod
import ReasLib.Analysis.Convex.Conjugate

/- Downstream checks: public entry point, real/complex fields, arbitrary filters and sets,
finite families, unconditional identities, and the existing optimization trajectory API. -/
noncomputable section
open scoped Gradient BigOperators

section Generic
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {f g : E → 𝕜} {f' g' x : E} {L : Filter E} {s : Set E}

example (hf : HasGradientAtFilter f f' x L) (hg : HasGradientAtFilter g g' x L)
    (c : 𝕜) : HasGradientAtFilter (fun y ↦ c - (f y + g y)) (-(f' + g')) x L :=
  (hf.add hg).const_sub c

example (hf : HasGradientWithinAt f f' s x) (hg : HasGradientWithinAt g g' s x)
    (c : 𝕜) : HasGradientWithinAt (fun y ↦ (f y - g y) + c) (f' - g') s x :=
  (hf.sub hg).add_const c

example (u : Finset ι) (A : ι → E → 𝕜) (A' : ι → E) (c : 𝕜)
    (h : ∀ i ∈ u, HasGradientAt (A i) (A' i) x) :
    HasGradientAt (fun y ↦ (∑ i ∈ u, A i y) + c) (∑ i ∈ u, A' i) x :=
  (HasGradientAt.sum h).add_const c

-- These checks deliberately have no differentiability hypothesis.
example (c : 𝕜) : ∇ (fun y ↦ c - (f y + c)) x = -∇ f x := by
  rw [gradient_const_sub, gradient_add_const]

example (h : ¬DifferentiableAt 𝕜 f x) (c : 𝕜) : ∇ (fun y ↦ c - f y) x = 0 := by
  rw [gradient_const_sub, gradient_eq_zero_of_not_differentiableAt h, neg_zero]
end Generic

example (f : ℂ → ℂ) (x c : ℂ) : gradient (fun y ↦ c - f y) x = -gradient f x :=
  gradient_const_sub c

example (f : ℝ → ℝ) (x c : ℝ) : gradient (fun y ↦ f y + c) x = gradient f x :=
  gradient_add_const c

section Trajectory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → ℝ} {counterpart : ℕ → E → E} {L : ℕ → ℝ} {x0 : E}

-- A future composite-objective consumer can apply the new interface at an existing iterate.
example {target : E → Set E}
    (hf : NonEuclideanGradientMethod.IsAdmissible target f counterpart L x0) (k : ℕ)
    (hg : DifferentiableAt ℝ g (NonEuclideanGradientMethod.iterate f counterpart L x0 k)) :
    gradient (fun y ↦ f y + g y) (NonEuclideanGradientMethod.iterate f counterpart L x0 k) =
      gradient f (NonEuclideanGradientMethod.iterate f counterpart L x0 k) +
      gradient g (NonEuclideanGradientMethod.iterate f counterpart L x0 k) :=
  gradient_add (NonEuclideanGradientMethod.differentiableAt hf k) hg
end Trajectory
