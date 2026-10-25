import ReasLib.Analysis.Calculus.LSmooth

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.GD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Original nine-field classes are restricted to the source recovery layer.
-- OPTLIB-0296
class GradientDescent (f : E → ℝ) (f' : E → E) (x0 : E) where
  x : ℕ → E
  a : ℕ → ℝ
  l : NNReal
  diff : ∀ x₁, HasGradientAt f (f' x₁) x₁
  smooth : LipschitzWith l f'
  update : ∀ k : ℕ, x (k + 1) = x k - a k • f' (x k)
  hl : l > 0
  step₁ : ∀ k, a k > 0
  initial : x 0 = x0

-- OPTLIB-0297
class Gradient_Descent_fix_stepsize (f : E → ℝ) (f' : E → E) (x0 : E) where
  x : ℕ → E
  a : ℝ
  l : NNReal
  diff : ∀ x₁, HasGradientAt f (f' x₁) x₁
  smooth : LipschitzWith l f'
  update : ∀ k : ℕ, x (k + 1) = x k - a • f' (x k)
  hl : l > (0 : ℝ)
  step₁ : a > 0
  initial : x 0 = x0

-- These normalized data records are test-only: the mathematical core takes explicit arguments.
structure VariableData (f : E → ℝ) (f' : E → E) (x0 : E) where
  x : ℕ → E
  a : ℕ → ℝ
  L : NNReal
  smooth : is_l_smooth_on f univ L
  field_eq : gradient f = f'
  update : ∀ k, x (k + 1) = x k - a k • gradient f (x k)
  L_pos : 0 < L
  step_pos : ∀ k, 0 < a k
  initial : x 0 = x0

structure FixedData (f : E → ℝ) (f' : E → E) (x0 : E) where
  x : ℕ → E
  a : ℝ
  L : NNReal
  smooth : is_l_smooth_on f univ L
  field_eq : gradient f = f'
  update : ∀ k, x (k + 1) = x k - a • gradient f (x k)
  L_pos : 0 < L
  step_pos : 0 < a
  initial : x 0 = x0

lemma smooth_of_field {f : E → ℝ} {g : E → E} {L : NNReal}
    (hd : ∀ x, HasGradientAt f (g x) x) (hl : LipschitzWith L g) :
    is_l_smooth_on f univ L := by
  apply is_l_smooth_on_iff_lipschitzOnWith_gradient.mpr
  refine ⟨fun x _ ↦ (hd x).differentiableAt, ?_⟩
  rw [gradient_eq hd]
  exact lipschitzOnWith_univ.mpr hl

-- Both directions and both inverse laws check all data, not just one final theorem.
def variableDataEquiv {f : E → ℝ} {f' : E → E} {x0 : E} :
    GradientDescent f f' x0 ≃ VariableData f f' x0 where
  toFun p := {
    x := p.x, a := p.a, L := p.l
    smooth := smooth_of_field p.diff p.smooth
    field_eq := gradient_eq p.diff
    update := by simpa only [gradient_eq p.diff] using p.update
    L_pos := p.hl, step_pos := p.step₁, initial := p.initial }
  invFun p := {
    x := p.x, a := p.a, l := p.L
    diff := fun z ↦ by simpa only [p.field_eq] using (p.smooth.1 z (mem_univ z)).hasGradientAt
    smooth := by
      have h := (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp p.smooth).2
      rw [p.field_eq] at h
      exact lipschitzOnWith_univ.mp h
    update := by simpa only [p.field_eq] using p.update
    hl := p.L_pos, step₁ := p.step_pos, initial := p.initial }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

def fixedDataEquiv {f : E → ℝ} {f' : E → E} {x0 : E} :
    Gradient_Descent_fix_stepsize f f' x0 ≃ FixedData f f' x0 where
  toFun p := {
    x := p.x, a := p.a, L := p.l
    smooth := smooth_of_field p.diff p.smooth
    field_eq := gradient_eq p.diff
    update := by simpa only [gradient_eq p.diff] using p.update
    L_pos := p.hl, step_pos := p.step₁, initial := p.initial }
  invFun p := {
    x := p.x, a := p.a, l := p.L
    diff := fun z ↦ by simpa only [p.field_eq] using (p.smooth.1 z (mem_univ z)).hasGradientAt
    smooth := by
      have h := (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp p.smooth).2
      rw [p.field_eq] at h
      exact lipschitzOnWith_univ.mp h
    update := by simpa only [p.field_eq] using p.update
    hl := p.L_pos, step₁ := p.step_pos, initial := p.initial }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

-- OPTLIB-0298: the actual original name is instGradientDescentOfGradient_Descent_fix_stepsize.
-- Reify its transport as a test-only def; no global parallel algorithm instance is installed.
@[reducible] def fixedToVariable {f : E → ℝ} {f' : E → E} {x₀ : E}
    [p : Gradient_Descent_fix_stepsize f f' x₀] : GradientDescent f f' x₀ where
  x := p.x
  diff := p.diff
  a := fun _ ↦ p.a
  update := p.update
  l := p.l
  hl := p.hl
  smooth := p.smooth
  step₁ := fun _ ↦ p.step₁
  initial := p.initial

theorem fixedToVariable_fields {f : E → ℝ} {f' : E → E} {x₀ : E}
    [p : Gradient_Descent_fix_stepsize f f' x₀] :
    (fixedToVariable (p := p)).x = p.x ∧
    (fixedToVariable (p := p)).a = (fun _ ↦ p.a) ∧
    (fixedToVariable (p := p)).l = p.l ∧
    (fixedToVariable (p := p)).diff = p.diff ∧
    (fixedToVariable (p := p)).smooth = p.smooth ∧
    (fixedToVariable (p := p)).update = p.update ∧
    (fixedToVariable (p := p)).hl = p.hl ∧
    (fixedToVariable (p := p)).step₁ = (fun _ ↦ p.step₁) ∧
    (fixedToVariable (p := p)).initial = p.initial := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end OptlibRecovery.GD
