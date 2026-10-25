import ReasLib.Optimization.Algorithms.ProximalGradient.ProximalGradient
import experiment.«optlib-merge».tests.ProxViewsDataRecovery
import experiment.«optlib-merge».tests.GDDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.PG
open OptlibRecovery.ProxViews
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
class proximal_gradient_method (f h:E→ℝ) (f':E→E) (x₀:E) where
  xm:E
  t:ℝ
  x:ℕ→E
  L:NNReal
  fconv:ConvexOn ℝ univ f
  hconv:ConvexOn ℝ univ h
  h₁:∀x₁:E,HasGradientAt f (f' x₁) x₁
  h₂:LipschitzWith L f'
  h₃:ContinuousOn h univ
  minphi:IsMinOn (f+h) univ xm
  tpos:0<t
  step:t ≤ 1/L
  ori:x 0=x₀
  hL:L>(0:ℝ)
  update:∀k:ℕ,prox_prop (t • h) (x k-t • f' (x k)) (x (k+1))

structure ExplicitData (f h:E→ℝ) (f':E→E) (x₀:E) where
  xm:E
  t:ℝ
  x:ℕ→E
  L:NNReal
  fconv:ConvexOn ℝ univ f
  hconv:ConvexOn ℝ univ h
  smooth:is_l_smooth_on f univ L
  field_eq:gradient f=f'
  h₃:ContinuousOn h univ
  minphi:IsMinOn (f+h) univ xm
  tpos:0<t
  step:t ≤ 1/L
  ori:x 0=x₀
  hL:L>(0:ℝ)
  update:∀k:ℕ,x (k+1) ∈ prox[(t • h).toEReal] (x k-t • gradient f (x k))

def explicitDataEquiv {f h:E→ℝ} {f':E→E} {x₀:E} :
    proximal_gradient_method f h f' x₀ ≃ ExplicitData f h f' x₀ where
  toFun p := {
    xm:=p.xm,t:=p.t,x:=p.x,L:=p.L,fconv:=p.fconv,hconv:=p.hconv
    smooth:=OptlibRecovery.GD.smooth_of_field p.h₁ p.h₂
    field_eq:=gradient_eq p.h₁
    h₃:=p.h₃,minphi:=p.minphi,tpos:=p.tpos,step:=p.step,ori:=p.ori,hL:=p.hL
    update:=by
      intro k
      rw [gradient_eq p.h₁]
      exact (prox_prop_iff _ _ _).mp (p.update k) }
  invFun p := {
    xm:=p.xm,t:=p.t,x:=p.x,L:=p.L,fconv:=p.fconv,hconv:=p.hconv
    h₁:=fun u=>by simpa only [p.field_eq] using (p.smooth.1 u (mem_univ u)).hasGradientAt
    h₂:=by
      have hl := (is_l_smooth_on_iff_lipschitzOnWith_gradient.mp p.smooth).2
      rw [p.field_eq] at hl
      exact lipschitzOnWith_univ.mp hl
    h₃:=p.h₃,minphi:=p.minphi,tpos:=p.tpos,step:=p.step,ori:=p.ori,hL:=p.hL
    update:=by
      intro k
      apply (prox_prop_iff _ _ _).mpr
      simpa only [p.field_eq] using p.update k }
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem explicitDataEquiv_x {f h:E→ℝ} {f':E→E} {x₀:E} (p:proximal_gradient_method f h f' x₀) :
    (explicitDataEquiv p).x=p.x := rfl

theorem explicitDataEquiv_t {f h:E→ℝ} {f':E→E} {x₀:E} (p:proximal_gradient_method f h f' x₀) :
    (explicitDataEquiv p).t=p.t := rfl

theorem explicitDataEquiv_xm {f h:E→ℝ} {f':E→E} {x₀:E} (p:proximal_gradient_method f h f' x₀) :
    (explicitDataEquiv p).xm=p.xm := rfl

theorem explicitDataEquiv_L {f h:E→ℝ} {f':E→E} {x₀:E} (p:proximal_gradient_method f h f' x₀) :
    (explicitDataEquiv p).L=p.L := rfl
end OptlibRecovery.PG
