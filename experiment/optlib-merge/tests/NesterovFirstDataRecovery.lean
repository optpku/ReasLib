import ReasLib.Optimization.Algorithms.ProximalGradient.AcceleratedProximalGradient
import experiment.«optlib-merge».tests.GDDataRecovery
import experiment.«optlib-merge».tests.ProxViewsDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.NesterovFirst
open OptlibRecovery.ProxViews
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
class Nesterov_first (f h: E → ℝ) (f' : E → E) (x0 : E) :=
  (l : NNReal) (x y : ℕ → E) (t γ : ℕ → ℝ) (hl : l > (0 : ℝ))
  (h₁ : ∀ x : E, HasGradientAt f (f' x) x) (convf : ConvexOn ℝ univ f)
  (h₂ : LipschitzWith l f') (convh : ConvexOn ℝ univ h)
  (oriy : y 0 = x 0) (oriγ : γ 0 = 1) (initial : x 0 = x0)
  (cond : ∀ n : ℕ+, (1 - γ n) * t n / γ n ^ 2 ≤ t (n - 1) / γ (n - 1) ^ 2)
  (tbound : ∀ k : ℕ, 0 < t k ∧ t k ≤ 1 / l) (γbound : ∀ n : ℕ, 0 < γ n ∧ γ n ≤ 1)
  (update1 : ∀ k : ℕ+, y k = x k + (γ k * (1 - γ (k - 1)) / γ (k - 1)) • (x k - x (k - 1)))
  (update2 : ∀ k : ℕ, prox_prop (t k • h) (y k - t k • f' (y k)) (x (k + 1)))

class Nesterov_first_fix_stepsize (f h: E → ℝ) (f' : E → E) (x0 : E) :=
  (l : NNReal) (hl : l > (0 : ℝ))
  (h₁ : ∀ x : E, HasGradientAt f (f' x) x) (convf: ConvexOn ℝ univ f)
  (h₂ : LipschitzWith l f') (convh : ConvexOn ℝ univ h)
  (x y : ℕ → E) (t γ : ℕ → ℝ) (oriy : y 0 = x 0) (initial : x 0 = x0)
  (teq : ∀ n : ℕ, t n = 1 / l) (γeq : ∀ n : ℕ, γ n = 2 / (2 + n))
  update1 : ∀ (k : ℕ+), y k = x k + (γ k * (1 - γ (k - 1)) / (γ (k - 1))) • (x k - x (k - 1))
  update2 : ∀ k:ℕ, prox_prop (t k • h) (y k - t k • f' (y k)) (x (k + 1))

structure ExplicitData (f h: E → ℝ) (f' : E → E) (x0 : E) :=
  (l : NNReal) (x y : ℕ → E) (t γ : ℕ → ℝ) (hl : l > (0 : ℝ))
  (smooth : is_l_smooth_on f univ l) (field_eq : gradient f = f') (convf : ConvexOn ℝ univ f)
   (convh : ConvexOn ℝ univ h)
  (oriy : y 0 = x 0) (oriγ : γ 0 = 1) (initial : x 0 = x0)
  (cond : ∀ n : ℕ+, (1 - γ n) * t n / γ n ^ 2 ≤ t (n - 1) / γ (n - 1) ^ 2)
  (tbound : ∀ k : ℕ, 0 < t k ∧ t k ≤ 1 / l) (γbound : ∀ n : ℕ, 0 < γ n ∧ γ n ≤ 1)
  (update1 : ∀ k : ℕ+, y k = x k + (γ k * (1 - γ (k - 1)) / γ (k - 1)) • (x k - x (k - 1)))
  (update2 : ∀ k : ℕ, x (k + 1) ∈ prox[(t k • h).toEReal] (y k - t k • gradient f (y k)))

structure FixedData (f h: E → ℝ) (f' : E → E) (x0 : E) :=
  (l : NNReal) (hl : l > (0 : ℝ))
  (smooth : is_l_smooth_on f univ l) (field_eq : gradient f = f') (convf: ConvexOn ℝ univ f)
   (convh : ConvexOn ℝ univ h)
  (x y : ℕ → E) (t γ : ℕ → ℝ) (oriy : y 0 = x 0) (initial : x 0 = x0)
  (teq : ∀ n : ℕ, t n = 1 / l) (γeq : ∀ n : ℕ, γ n = 2 / (2 + n))
  update1 : ∀ (k : ℕ+), y k = x k + (γ k * (1 - γ (k - 1)) / (γ (k - 1))) • (x k - x (k - 1))
  update2 : ∀ k:ℕ, x (k + 1) ∈ prox[(t k • h).toEReal] (y k - t k • gradient f (y k))


def explicitDataEquiv {f h : E → ℝ} {f' : E → E} {x0 : E} :
    Nesterov_first f h f' x0 ≃ ExplicitData f h f' x0 where
  toFun p := {
    l:=p.l,x:=p.x,y:=p.y,t:=p.t,γ:=p.γ,hl:=p.hl,convf:=p.convf,convh:=p.convh,oriy:=p.oriy,oriγ:=p.oriγ,initial:=p.initial,cond:=p.cond,tbound:=p.tbound,γbound:=p.γbound,update1:=p.update1
    smooth:=OptlibRecovery.GD.smooth_of_field p.h₁ p.h₂
    field_eq:=gradient_eq p.h₁
    update2:=by
      intro k
      rw [gradient_eq p.h₁]
      exact (prox_prop_iff _ _ _).mp (p.update2 k) }
  invFun p := {
    l:=p.l,x:=p.x,y:=p.y,t:=p.t,γ:=p.γ,hl:=p.hl,convf:=p.convf,convh:=p.convh,oriy:=p.oriy,oriγ:=p.oriγ,initial:=p.initial,cond:=p.cond,tbound:=p.tbound,γbound:=p.γbound,update1:=p.update1
    h₁:=fun u=>by simpa only [p.field_eq] using (p.smooth.1 u (mem_univ u)).hasGradientAt
    h₂:=by
      have hl := (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp p.smooth).2
      rw [p.field_eq] at hl
      exact lipschitzOnWith_univ.mp hl
    update2:=by
      intro k
      apply (prox_prop_iff _ _ _).mpr
      simpa only [p.field_eq] using p.update2 k }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem explicitDataEquiv_x {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first f h f' x0) : (explicitDataEquiv p).x=p.x := rfl

theorem explicitDataEquiv_y {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first f h f' x0) : (explicitDataEquiv p).y=p.y := rfl

theorem explicitDataEquiv_t {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first f h f' x0) : (explicitDataEquiv p).t=p.t := rfl

theorem explicitDataEquiv_γ {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first f h f' x0) : (explicitDataEquiv p).γ=p.γ := rfl

theorem explicitDataEquiv_l {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first f h f' x0) : (explicitDataEquiv p).l=p.l := rfl

def fixedDataEquiv {f h : E → ℝ} {f' : E → E} {x0 : E} :
    Nesterov_first_fix_stepsize f h f' x0 ≃ FixedData f h f' x0 where
  toFun p := {
    l:=p.l,x:=p.x,y:=p.y,t:=p.t,γ:=p.γ,hl:=p.hl,convf:=p.convf,convh:=p.convh,oriy:=p.oriy,initial:=p.initial,teq:=p.teq,γeq:=p.γeq,update1:=p.update1
    smooth:=OptlibRecovery.GD.smooth_of_field p.h₁ p.h₂
    field_eq:=gradient_eq p.h₁
    update2:=by
      intro k
      rw [gradient_eq p.h₁]
      exact (prox_prop_iff _ _ _).mp (p.update2 k) }
  invFun p := {
    l:=p.l,x:=p.x,y:=p.y,t:=p.t,γ:=p.γ,hl:=p.hl,convf:=p.convf,convh:=p.convh,oriy:=p.oriy,initial:=p.initial,teq:=p.teq,γeq:=p.γeq,update1:=p.update1
    h₁:=fun u=>by simpa only [p.field_eq] using (p.smooth.1 u (mem_univ u)).hasGradientAt
    h₂:=by
      have hl := (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp p.smooth).2
      rw [p.field_eq] at hl
      exact lipschitzOnWith_univ.mp hl
    update2:=by
      intro k
      apply (prox_prop_iff _ _ _).mpr
      simpa only [p.field_eq] using p.update2 k }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem fixedDataEquiv_x {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedDataEquiv p).x=p.x := rfl

theorem fixedDataEquiv_y {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedDataEquiv p).y=p.y := rfl

theorem fixedDataEquiv_t {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedDataEquiv p).t=p.t := rfl

theorem fixedDataEquiv_γ {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedDataEquiv p).γ=p.γ := rfl

theorem fixedDataEquiv_l {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedDataEquiv p).l=p.l := rfl

@[reducible] def fixedToVariable {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : Nesterov_first f h f' x0 where
  l:=p.l
  x:=p.x
  y:=p.y
  t:=p.t
  γ:=p.γ
  hl:=p.hl
  h₁:=p.h₁
  h₂:=p.h₂
  convf:=p.convf
  convh:=p.convh
  oriy:=p.oriy
  oriγ:=by rw [p.γeq 0]; norm_num
  initial:=p.initial
  cond:=by
    intro n
    rw [p.teq n, p.teq (n-1), p.γeq n, p.γeq (n-1)]
    have hn : 1 ≤ (n : ℕ) := n.pos
    rw [Nat.cast_sub hn]
    norm_num only [Nat.cast_one]
    have hL : (p.l : ℝ) ≠ 0 := p.hl.ne'
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    field_simp
    nlinarith
  tbound:=by intro k; rw [p.teq k]; exact ⟨one_div_pos.mpr p.hl, le_rfl⟩
  γbound:=by
    intro n
    rw [p.γeq n]
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2+n)).mpr
      simp
  update1:=p.update1
  update2:=p.update2

instance instNesterov_firstOfNesterov_first_fix_stepsize {f h : E → ℝ} {f' : E → E} {x0 : E}
    [p : Nesterov_first_fix_stepsize f h f' x0] : Nesterov_first f h f' x0 := fixedToVariable p

theorem fixedToVariable_x {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedToVariable p).x=p.x := rfl

theorem fixedToVariable_y {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedToVariable p).y=p.y := rfl

theorem fixedToVariable_t {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedToVariable p).t=p.t := rfl

theorem fixedToVariable_γ {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedToVariable p).γ=p.γ := rfl

theorem fixedToVariable_l {f h : E → ℝ} {f' : E → E} {x0 : E}
    (p : Nesterov_first_fix_stepsize f h f' x0) : (fixedToVariable p).l=p.l := rfl

end OptlibRecovery.NesterovFirst
