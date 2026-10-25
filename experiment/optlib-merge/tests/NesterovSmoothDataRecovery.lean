import ReasLib.Optimization.Algorithms.ProximalGradient.NesterovSmooth
import experiment.«optlib-merge».tests.GDDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.NesterovSmooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
class Nesterov (f : E → ℝ) (f' : E → E) (γ : ℕ+ → ℝ) (initial_point : E) where
  x : ℕ → E
  y : ℕ+ → E
  v : ℕ → E
  l : NNReal
  diff : ∀ u, HasGradientAt f (f' u) u
  update1 : ∀ k : ℕ+, y k = (1-γ k) • x (k-1) + γ k • v (k-1)
  update2 : ∀ k : ℕ+, x k = y k - (1/(l : ℝ)) • f' (y k)
  update3 : ∀ k : ℕ+, v k = x (k-1) + (1/γ k) • (x k-x (k-1))
  hl : 0 < l
  smooth : LipschitzWith l f'
  initial1 : γ 1 = 1
  initial2 : v 0 = initial_point

structure ExplicitData (f : E → ℝ) (f' : E → E) (γ : ℕ+ → ℝ) (initial_point : E) where
  x : ℕ → E
  y : ℕ+ → E
  v : ℕ → E
  l : NNReal
  smooth : is_l_smooth_on f univ l
  field_eq : gradient f = f'
  update1 : ∀ k : ℕ+, y k = (1-γ k) • x (k-1) + γ k • v (k-1)
  update2 : ∀ k : ℕ+, x k = y k - (1/(l : ℝ)) • gradient f (y k)
  update3 : ∀ k : ℕ+, v k = x (k-1) + (1/γ k) • (x k-x (k-1))
  hl : 0 < l
  initial1 : γ 1 = 1
  initial2 : v 0 = initial_point

def explicitDataEquiv {f : E → ℝ} {f' : E → E} {γ : ℕ+ → ℝ} {x₀ : E} :
    Nesterov f f' γ x₀ ≃ ExplicitData f f' γ x₀ where
  toFun p := {
    x:=p.x, y:=p.y, v:=p.v, l:=p.l
    smooth:=OptlibRecovery.GD.smooth_of_field p.diff p.smooth
    field_eq:=gradient_eq p.diff
    update1:=p.update1
    update2:=by simpa only [gradient_eq p.diff] using p.update2
    update3:=p.update3, hl:=p.hl, initial1:=p.initial1, initial2:=p.initial2 }
  invFun p := {
    x:=p.x, y:=p.y, v:=p.v, l:=p.l
    diff:=fun u=>by simpa only [p.field_eq] using (p.smooth.1 u (mem_univ u)).hasGradientAt
    smooth:=by
      have h := (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp p.smooth).2
      rw [p.field_eq] at h
      exact lipschitzOnWith_univ.mp h
    update1:=p.update1
    update2:=by simpa only [p.field_eq] using p.update2
    update3:=p.update3, hl:=p.hl, initial1:=p.initial1, initial2:=p.initial2 }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem explicitDataEquiv_x {f : E → ℝ} {f' : E → E} {γ : ℕ+ → ℝ} {x₀ : E}
    (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).x = p.x := rfl
theorem explicitDataEquiv_y {f : E → ℝ} {f' : E → E} {γ : ℕ+ → ℝ} {x₀ : E}
    (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).y = p.y := rfl
theorem explicitDataEquiv_v {f : E → ℝ} {f' : E → E} {γ : ℕ+ → ℝ} {x₀ : E}
    (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).v = p.v := rfl
theorem explicitDataEquiv_l {f : E → ℝ} {f' : E → E} {γ : ℕ+ → ℝ} {x₀ : E}
    (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).l = p.l := rfl
end OptlibRecovery.NesterovSmooth
