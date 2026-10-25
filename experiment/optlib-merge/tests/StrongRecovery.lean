import ReasLib.Analysis.Convex.StrongConvex
import Mathlib.Analysis.Calculus.Gradient.Basic
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Strong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Set E} {f : E → ℝ} {m : ℝ} {xm xm' : E} {f' : E → E}

theorem Strongly_Convex_Bound (m : ℝ) (strongly_convex: StrongConvexOn s m f):
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
     ∀ ⦃a⦄, 0 < a → ∀ ⦃b⦄, 0 < b → a + b = 1 → f (a • x + b • y)
       ≤ a * f x + b * f y - m / 2 * a * b * ‖x - y‖ ^ 2 := by
  intro x hx y hy a ha b hb hab
  convert strongly_convex.2 hx hy ha.le hb.le hab using 1
  simp only [smul_eq_mul]
  ring

theorem stronglyConvexOn_def (hs : Convex ℝ s)
    (hfun : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
      ∀ ⦃a⦄, 0 ≤ a → ∀ ⦃b⦄, 0 ≤ b → a + b = 1 → f (a • x + b • y)
        ≤ a * f x + b * f y - m / 2 * a * b * ‖x - y‖ ^ 2) :
    StrongConvexOn s m f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  convert hfun hx hy ha hb hab using 1
  simp only [smul_eq_mul]
  ring

theorem Strongly_Convex_Unique_Minima (hsc: StrongConvexOn s m f) {mp : m > 0}
    (min: IsMinOn f s xm) (min' : IsMinOn f s xm') (hxm : xm ∈ s) (hxm' : xm' ∈ s): xm = xm' := by
  exact (hsc.strictConvexOn mp).eq_of_isMinOn min min' hxm hxm' 

lemma strongconvex_of_convex_add_sq (f : E → ℝ) (x : E) (hfun : ConvexOn ℝ univ f) :
    StrongConvexOn univ (1 : ℝ) fun u ↦ f u + ‖u - x‖ ^ 2 / 2 := by
  convert hfun.strongConvexOn_add_quadratic (1 : ℝ) x using 1
  funext u
  dsimp
  ring

variable [CompleteSpace E]

theorem Strong_Convex_lower (hsc : StrongConvexOn s m f) (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) :
    ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2 := by
  intro x hx y hy
  have h := (strongConvexOn_iff_monotone_fderiv hsc.1
    (fun x hx ↦ (hf x hx).hasFDerivAt)).mp hsc x hx y hy
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply, inner_sub_left] using h

theorem Lower_Strong_Convex (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2) :
    StrongConvexOn s m f := by
  apply (strongConvexOn_iff_monotone_fderiv hs (fun x hx ↦ (hf x hx).hasFDerivAt)).mpr
  intro x hx y hy
  simpa only [ContinuousLinearMap.sub_apply, toDual_apply_apply, inner_sub_left] using h x hx y hy

theorem Strong_Convex_iff_lower (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) (hs : Convex ℝ s) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, inner ℝ (f' x - f' y) (x - y) ≥ m * ‖x - y‖ ^ 2 := by
  exact ⟨fun h x hx y hy ↦ Strong_Convex_lower h hf x hx y hy,
    fun h ↦ Lower_Strong_Convex hf hs h⟩

theorem Strong_Convex_second_lower (hsc: StrongConvexOn s m f)
    (hf : ∀ x ∈ s, HasGradientAt f (f' x) x) : ∀ x ∈ s, ∀ y ∈ s,
    f y ≥ f x + inner ℝ (f' x) (y - x) + m / 2 * ‖y - x‖ ^ 2 := by
  intro x hx y hy
  simpa only [toDual_apply_apply] using
    hsc.firstOrder_of_hasFDerivAt (hf x hx).hasFDerivAt hx hy

end OptlibRecovery.Strong
