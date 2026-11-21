module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder

/-! # Affine and quadratic gradient models -/

@[expose] public section

open scoped Gradient InnerProductSpace
open InnerProductSpace

universe u

namespace ReasLib.Analysis.Convex

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The affine first-order model at `x` adds the pairing of the displacement with the gradient
of `f` at `x` to the value `f x`. -/
def gradientAffineModel (f : H → ℝ) (x : H) : H → ℝ :=
  fun y ↦ f x + ⟪y - x, ∇ f x⟫_ℝ

/-- The quadratic gradient model adds the correction `β / 2 * ‖y - x‖²` with positive curvature
`β` to the affine first-order model at `x`. -/
def gradientQuadraticModel (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H) : H → ℝ :=
  fun y ↦ gradientAffineModel f x y + ((β : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ)

/-- For an everywhere differentiable convex function with `β`-Lipschitz gradient, the affine model
minorizes the function and the quadratic model of curvature `β` majorizes it pointwise. -/
theorem gradientModels_sandwich
    (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H)
    (hDiff : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    (hLip : LipschitzWith (Real.toNNReal (β : ℝ)) (∇ f)) :
    gradientAffineModel f x ≤ f ∧ f ≤ gradientQuadraticModel f β x := by
  constructor
  · intro y
    have hDeriv : HasFDerivAt f (toDual ℝ H (∇ f x)) x := by
      rw [toDual_gradient]
      exact (hDiff x).hasFDerivAt
    have hSupport :=
      hconv.firstOrder_of_hasFDerivAt hDeriv (Set.mem_univ x) (Set.mem_univ y)
    simpa only [gradientAffineModel, toDual_apply_apply, real_inner_comm (y - x) (∇ f x)]
      using hSupport
  · intro y
    have hSmooth : is_l_smooth_on f Set.univ (Real.toNNReal (β : ℝ)) :=
      is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr ⟨fun z _ ↦ hDiff z, hLip.lipschitzOnWith⟩
    have hβ : 0 ≤ (β : ℝ) := (show 0 < (β : ℝ) from β.property).le
    simpa only [gradientQuadraticModel, gradientAffineModel, Real.coe_toNNReal _ hβ,
      real_inner_comm (y - x) (∇ f x), norm_sub_rev x y]
      using is_l_smooth_on_univ_descent_lemma hSmooth x y

/-- Both gradient models of an arbitrary function `f` agree with `f` at the base point `x`. -/
theorem gradientModels_eq_at_base
    (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H) :
    gradientAffineModel f x x = f x ∧ gradientQuadraticModel f β x x = f x := by
  simp [gradientAffineModel, gradientQuadraticModel]

/-- At the base point `x`, both gradient models of an arbitrary function `f` have Fréchet
derivative equal to the continuous linear functional corresponding to `∇ f x` under `toDual`. -/
theorem gradientModels_hasFDerivAt_base
    (f : H → ℝ) (β : Set.Ioi (0 : ℝ)) (x : H) :
    HasFDerivAt (gradientAffineModel f x) (toDual ℝ H (∇ f x)) x ∧
      HasFDerivAt (gradientQuadraticModel f β x) (toDual ℝ H (∇ f x)) x := by
  have hSub := hasFDerivAt_sub_const (𝕜 := ℝ) (x := x) x
  have hAffine : HasFDerivAt (gradientAffineModel f x) (toDual ℝ H (∇ f x)) x := by
    have hLinear := (toDual ℝ H (∇ f x)).hasFDerivAt.comp x hSub
    have hAffineEq :
        (fun y ↦ f x + ⟪∇ f x, y - x⟫_ℝ) = gradientAffineModel f x := by
      funext y
      exact congrArg (f x + ·) (real_inner_comm (y - x) (∇ f x))
    rw [← hAffineEq]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, toDual_apply_apply]
      using hLinear.const_add (f x)
  have hSq : HasFDerivAt (fun y : H ↦ ‖y - x‖ ^ (2 : ℕ)) (0 : H →L[ℝ] ℝ) x := by
    simpa using hSub.norm_sq
  refine ⟨hAffine, ?_⟩
  change HasFDerivAt
    (gradientAffineModel f x + fun y ↦ ((β : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))
    (toDual ℝ H (∇ f x)) x
  simpa only [smul_zero, add_zero]
    using hAffine.add (hSq.const_mul ((β : ℝ) / 2))

end

end ReasLib.Analysis.Convex
