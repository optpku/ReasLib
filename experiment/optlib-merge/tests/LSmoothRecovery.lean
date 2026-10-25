import ReasLib.Analysis.Calculus.LSmooth.Cocoercive

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.LSmooth

-- OPTLIB-0695
theorem lipschitz_continuous_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → (E →L[ℝ] ℝ)} {l : NNReal}
    (hd : ∀ x : E, HasFDerivAt f (f' x) x)
    (hl : LipschitzWith l f') :
    ∀ (x y : E), f y ≤ f x + (f' x) (y - x)
      + l / 2 * ‖y - x‖ ^ 2 := by
  have he : fderiv ℝ f = f' := funext (fun x ↦ (hd x).fderiv)
  have hsmooth : is_l_smooth_on f univ l :=
    ⟨fun x _ ↦ (hd x).differentiableAt, by rw [he]; exact lipschitzOnWith_univ.mpr hl⟩
  intro x y
  simpa only [(hd x).fderiv] using hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {f' : E → E} {l : NNReal}

-- OPTLIB-0696
theorem lower_to_lipschitz (h₂ : ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2)
    (hl : l > 0) : LipschitzWith l f' := by
  exact lipschitzOnWith_univ.mp
    (lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner hl (fun x _ y _ ↦ h₂ x y))

end Inner
section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {f' : E → E} {l : NNReal} {xm : E} {s v : Set E}

private lemma smooth_of_field (hf : ∀ x, HasGradientAt f (f' x) x)
    (hl : LipschitzWith l f') : is_l_smooth_on f univ l := by
  apply is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
  refine ⟨fun x _ ↦ (hf x).differentiableAt, ?_⟩
  rw [gradient_eq hf]
  exact lipschitzOnWith_univ.mpr hl

-- OPTLIB-0697
theorem lipschitz_continuos_upper_bound'
    (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁) (h₂ : LipschitzWith l f') :
    ∀ x y : E, f y ≤ f x + inner ℝ (f' x) (y - x) + l / 2 * ‖y - x‖ ^ 2 := by
  have hsmooth := smooth_of_field h₁ h₂
  intro x y
  simpa only [(h₁ x).hasFDerivAt.fderiv, toDual_apply_apply] using
    hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)

-- OPTLIB-0698
theorem lipschitz_minima_lower_bound (h₁ : ∀ x : E, HasGradientAt f (f' x) x)
    (h₂ : LipschitzWith l f') (min: IsMinOn f Set.univ xm) (hl : l > 0):
    ∀ x : E, 1 / (2 * l) * ‖f' x‖ ^ 2 ≤ f x - f xm := by
  have hsmooth := smooth_of_field h₁ h₂
  apply inv_two_mul_norm_sq_le_sub_of_quadratic_upper_model (L := (l : ℝ)) hl _ min
  intro x y
  simpa only [(h₁ x).hasFDerivAt.fderiv, toDual_apply_apply] using
    hsmooth.upper_bound convex_univ (mem_univ x) (mem_univ y)

-- OPTLIB-0699
theorem lipschitz_to_lnorm_sub_convex (hs : Convex ℝ s)
    (h₁ : ∀ x ∈ s, HasGradientAt f (f' x) x) (h₂ : LipschitzOnWith l f' s) (hl : l > 0) :
    ConvexOn ℝ s (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x) := by
  have hsmooth : is_l_smooth_on f s l := by
    apply is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
    refine ⟨fun x hx ↦ (h₁ x hx).differentiableAt, ?_⟩
    rw [lipschitzOnWith_iff_norm_sub_le] at h₂ ⊢
    intro x hx y hy
    rw [(h₁ x hx).gradient, (h₁ y hy).gradient]
    exact h₂ hx hy
  apply (convexOn_quadratic_sub_iff_fderiv_upper_model hs
    (fun x hx ↦ (h₁ x hx).differentiableAt)).mpr
  exact fun x hx y hy ↦ hsmooth.upper_bound hs hx hy

-- OPTLIB-0700
theorem convex_to_lower {l : ℝ} (h₁ : ∀ x : E, HasGradientAt f (f' x) x)
    (h₂ : ConvexOn ℝ Set.univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x)) (lp : l > 0)
    (hfun: ConvexOn ℝ Set.univ f) (x : E) (y : E) :
    inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2 := by
  simpa only [gradient_eq h₁] using
    (convexOn_quadratic_sub_iff_gradient_cocoercive
      (fun x ↦ (h₁ x).differentiableAt) hfun lp).mp h₂ x y

-- OPTLIB-0701
theorem lipschitz_to_lower (h₁ : ∀ x, HasGradientAt f (f' x) x) (h₂ : LipschitzWith l f')
    (hfun : ConvexOn ℝ Set.univ f) (hl : l > 0) :
    ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2 := by
  simpa only [gradient_eq h₁] using
    (is_l_smooth_on_univ_iff_gradient_cocoercive hfun hl).mp (smooth_of_field h₁ h₂) |>.2

-- OPTLIB-0702
theorem lower_iff_lipschitz (h₁ : ∀ x, HasGradientAt f (f' x) x) (hfun: ConvexOn ℝ Set.univ f)
    (hl : l > 0) : LipschitzWith l f' ↔
    ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2 := by
  constructor
  · intro hL
    simpa only [gradient_eq h₁] using
      (is_l_smooth_on_univ_iff_gradient_cocoercive hfun hl).mp (smooth_of_field h₁ hL) |>.2
  · intro hco
    have hco' : ∀ x y : E, 1 / (l : ℝ) * ‖gradient f x - gradient f y‖ ^ 2 ≤
        inner ℝ (gradient f x - gradient f y) (x - y) := by simpa only [gradient_eq h₁] using hco
    have hsmooth := (is_l_smooth_on_univ_iff_gradient_cocoercive hfun hl).mpr
      ⟨fun x ↦ (h₁ x).differentiableAt, hco'⟩
    apply lipschitzOnWith_univ.mp
    simpa only [gradient_eq h₁] using (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp hsmooth).2

-- OPTLIB-0703
theorem lipshictz_iff_lnorm_sub_convex (h₁ : ∀ x, HasGradientAt f (f' x) x)
    (hfun: ConvexOn ℝ Set.univ f) (hl : l > 0) : LipschitzWith l f' ↔
    ConvexOn ℝ univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x) := by
  have hC := convexOn_quadratic_sub_iff_gradient_cocoercive
    (fun x ↦ (h₁ x).differentiableAt) hfun (show (0 : ℝ) < l from hl)
  have hH := is_l_smooth_on_univ_iff_gradient_cocoercive hfun hl
  constructor
  · intro hL
    exact hC.mpr (hH.mp (smooth_of_field h₁ hL)).2
  · intro hshift
    have hsmooth := hH.mpr ⟨fun x ↦ (h₁ x).differentiableAt, hC.mp hshift⟩
    apply lipschitzOnWith_univ.mp
    simpa only [gradient_eq h₁] using (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp hsmooth).2

-- OPTLIB-0704
theorem lower_iff_lnorm_sub_convex (h₁ : ∀ x, HasGradientAt f (f' x) x)
    (hfun: ConvexOn ℝ Set.univ f) (hl : l > 0) : ConvexOn ℝ univ (fun x ↦ l / 2 * ‖x‖ ^ 2 - f x)
    ↔ ∀ x y, inner ℝ (f' x - f' y) (x - y) ≥ 1 / l * ‖f' x - f' y‖ ^ 2 := by
  simpa only [gradient_eq h₁] using
    (convexOn_quadratic_sub_iff_gradient_cocoercive
      (fun x ↦ (h₁ x).differentiableAt) hfun (show (0 : ℝ) < l from hl))

end Hilbert
end OptlibRecovery.LSmooth
