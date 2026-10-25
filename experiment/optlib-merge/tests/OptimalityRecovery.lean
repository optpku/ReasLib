import ReasLib.Analysis.Convex.Optimality
import ReasLib.Analysis.Calculus.Gradient.Add

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Optimality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {x xm : E} {f : E → ℝ} {f' : E → E} {s : Set E}

-- OPTLIB-0787
def DescentDirection (d : E) (x : E) (_ : HasGradientAt f (f' x) x) : Prop :=
  inner ℝ (f' x) d < (0 : ℝ)

theorem descentDirection_iff (d : E) (x : E) (h : HasGradientAt f (f' x) x) :
    DescentDirection d x h ↔ inner ℝ (f' x) d < 0 := Iff.rfl

-- OPTLIB-0788
theorem optimal_no_descent_direction (hf : ∀ x : E, HasGradientAt f (f' x) x)
    (min : IsMinOn f univ xm) (hfc : ContinuousOn f' univ) :
    ∀ d : E, ¬ (DescentDirection d xm (hf xm)) := by
  have hz := (min.isLocalMin (by simp)).hasFDerivAt_eq_zero (hf xm).hasFDerivAt
  have hg : f' xm = 0 := (toDual ℝ E).injective (by simpa using hz)
  intro d
  simp [DescentDirection, hg]

-- OPTLIB-0789
theorem first_order_unconstrained (hf : ∀ x : E, HasGradientAt f (f' x) x) (min : IsMinOn f univ xm)
    (hfc : ContinuousOn f' univ) : f' xm = 0 := by
  have hz := (min.isLocalMin (by simp)).hasFDerivAt_eq_zero (hf xm).hasFDerivAt
  exact (toDual ℝ E).injective (by simpa using hz)

-- OPTLIB-0790
theorem first_order_convex (hf : ∀ x : E, HasGradientAt f (f' x) x) (hcon : ConvexOn ℝ univ f)
    (hfm : f' xm = 0) : IsMinOn f univ xm := by
  apply (hcon.isMinOn_univ_iff_fderiv_eq_zero (hf xm).differentiableAt).mpr
  rw [(hf xm).hasFDerivAt.fderiv, hfm, map_zero]

-- OPTLIB-0791
theorem first_order_convex_iff (hf : ∀ x : E, HasGradientAt f (f' x) x) (hcon : ConvexOn ℝ univ f)
    (hfc : ContinuousOn f' univ) :
    IsMinOn f univ xm ↔ f' xm = 0 := by
  rw [hcon.isMinOn_univ_iff_fderiv_eq_zero (hf xm).differentiableAt,
    (hf xm).hasFDerivAt.fderiv]
  exact ⟨fun h ↦ (toDual ℝ E).injective (by simpa using h), fun h ↦ by simp [h]⟩

end OptlibRecovery.Optimality
