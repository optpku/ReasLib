import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Calculus.Gradient.Add

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.ConvexFunction
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {f' : E → (E →L[ℝ] ℝ)} {x y x' : E} {s : Set E}

-- OPTLIB-0365
lemma point_proportion {a b: ℝ} (_ : 0 ≤ a) (_ : 0 ≤ b) (sumab: a + b = 1)
  (hpoint : x' = a • x + b • y) :  x - x' =  b • (x - y) := by
  subst x'
  have ha : a = 1 - b := by linarith
  subst a
  simpa only [AffineMap.lineMap_apply_module, vsub_eq_sub] using
    (AffineMap.left_vsub_lineMap x y b)

-- OPTLIB-0366
theorem Convex_first_order_condition {s : Set E}
    (h : HasFDerivAt f (f' x) x) (hf : ConvexOn ℝ s f) (xs : x ∈ s) :
    ∀ y ∈ s, f x + f' x (y - x) ≤ f y := by
  intro y hy
  exact hf.firstOrder_of_hasFDerivAt h xs hy

-- OPTLIB-0367
theorem Convex_first_order_condition_inverse {f : E → ℝ} {f' : E → (E →L[ℝ] ℝ)}
    {s : Set E} (h : ∀ x ∈ s, HasFDerivAt f (f' x) x) (h₁: Convex ℝ s)
    (h₂ : ∀ (x : E), x ∈ s → ∀ (y : E), y ∈ s → f x + f' x (y - x) ≤ f y) : ConvexOn ℝ s f := by
  exact convexOn_of_forall_linear_support (g := fun x ↦ (f' x).toLinearMap) h₁ h₂

-- OPTLIB-0368
theorem Convex_first_order_condition_iff (h₁ : Convex ℝ s) (h : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + f' x (y - x) ≤ f y := by
  exact convexOn_iff_forall_fderiv_support h₁ h

-- OPTLIB-0369
theorem Convex_monotone_gradient (hfun: ConvexOn ℝ s f) (h : ∀ x ∈ s , HasFDerivAt f (f' x) x) :
    ∀ x ∈ s, ∀ y ∈ s, (f' x - f' y) (x - y) ≥ 0 := by
  exact (convexOn_iff_monotone_fderiv hfun.1 h).mp hfun

end Normed
section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {f' : E → E} {s : Set E} {x : E}

-- OPTLIB-0370
theorem Convex_first_order_condition' (h : HasGradientAt f (f' x) x) (hf : ConvexOn ℝ s f)
    (xs : x ∈ s) : ∀ (y : E), y ∈ s → f x + inner ℝ (f' x) (y - x) ≤ f y := by
  intro y hy
  exact hf.firstOrder_of_hasFDerivAt h.hasFDerivAt xs hy

-- OPTLIB-0371
theorem Convex_first_order_condition_inverse'  (h : ∀ x ∈ s , HasGradientAt f (f' x) x)
    (h₁ : Convex ℝ s) (h₂ : ∀ x : E, x ∈ s → ∀ y : E, y ∈ s → f x + inner ℝ (f' x) (y - x) ≤ f y) :
    ConvexOn ℝ s f := by
  exact convexOn_of_forall_linear_support
    (g := fun x ↦ (toDual ℝ E (f' x)).toLinearMap) h₁ h₂

-- OPTLIB-0372
theorem Convex_first_order_condition_iff' (h₁ : Convex ℝ s) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + inner ℝ (f' x) (y - x) ≤ f y := by
  exact convexOn_iff_forall_fderiv_support h₁ (fun x hx ↦ (h x hx).hasFDerivAt)

-- OPTLIB-0373
theorem Convex_monotone_gradient' (hfun: ConvexOn ℝ s f) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ (0 : ℝ) := by
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    inner_sub_left] using
    (convexOn_iff_monotone_fderiv hfun.1 (fun x hx ↦ (h x hx).hasFDerivAt)).mp hfun

-- OPTLIB-0374
theorem monotone_gradient_convex' (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (mono: ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ (0 : ℝ)) : ConvexOn ℝ s f := by
  apply (convexOn_iff_monotone_fderiv h₁ (fun x hx ↦ (hf x hx).hasFDerivAt)).mpr
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    inner_sub_left] using mono

-- OPTLIB-0375
theorem monotone_gradient_iff_convex' (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x):
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ (0 : ℝ) := by
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    inner_sub_left] using
    (convexOn_iff_monotone_fderiv h₁ (fun x hx ↦ (hf x hx).hasFDerivAt))

-- OPTLIB-0376
theorem monotone_gradient_convex {f' : E → (E →L[ℝ] ℝ)} (h₁ : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (mono : ∀ x ∈ s, ∀ y ∈ s, (f' x - f' y) (x - y) ≥ 0) : ConvexOn ℝ s f := by
  exact (convexOn_iff_monotone_fderiv h₁ hf).mpr mono

-- OPTLIB-0377
theorem montone_gradient_iff_convex {f' : E → (E →L[ℝ] ℝ)}
    (h₁ : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x):
    ConvexOn ℝ s f ↔  ∀ x ∈ s, ∀ y ∈ s, (f' x - f' y) (x - y) ≥ (0 : ℝ) := by
  exact convexOn_iff_monotone_fderiv h₁ hf

-- OPTLIB-0378
theorem monotone_gradient_strict_convex (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (mono: ∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner ℝ (f' x - f' y) (x - y) > (0 : ℝ)) :
    StrictConvexOn ℝ s f := by
  apply (strictConvexOn_iff_strictMono_fderiv hs (fun x hx ↦ (hf x hx).hasFDerivAt)).mpr
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    inner_sub_left] using mono

-- OPTLIB-0379
theorem strict_convex_monotone_gradient (hf : ∀ x ∈ s, HasGradientAt f (f' x) x)
    (h₁ : StrictConvexOn ℝ s f ) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner ℝ (f' x - f' y) (x - y) > (0 : ℝ) := by
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    inner_sub_left] using
    (strictConvexOn_iff_strictMono_fderiv h₁.1 (fun x hx ↦ (hf x hx).hasFDerivAt)).mp h₁

-- OPTLIB-0380
theorem strict_convex_iff_monotone_gradient
    (hs: Convex ℝ s) (h : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → inner ℝ (f' x - f' y) (x - y) > (0 : ℝ))
    ↔ StrictConvexOn ℝ s f := by
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply,
    inner_sub_left] using
    (strictConvexOn_iff_strictMono_fderiv hs (fun x hx ↦ (h x hx).hasFDerivAt)).symm

end Hilbert
end OptlibRecovery.ConvexFunction
