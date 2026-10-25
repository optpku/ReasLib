import ReasLib
import experiment.«optlib-merge».tests.NesterovFirstRecovery
noncomputable section
open Set InnerProductSpace
open OptlibRecovery.NesterovFirst

example {g V A B : ℕ → ℤ} (hi : B 0=0) (hg : ∀ n, 0 ≤ g (n+1))
    (hr : ∀ n, A (n+1)*B (n+1) ≤ A n)
    (hs : ∀ n, A n*(g (n+1)-B n*g n) ≤ V n-V (n+1)) (k : ℕ) :
    A k*g (k+1)+V (k+1) ≤ V 0 := weighted_potential_le_initial hi hg hr hs k

example (k : ℕ) : (-1 : ℤ)*0+0 ≤ 0 := by
  exact weighted_potential_le_initial (g:=fun _=>0) (V:=fun _=>0) (A:=fun _=>(-1 : ℤ))
    (B:=fun n=>if n=0 then 0 else 1) (by norm_num) (by intro; norm_num)
    (by intro n; simp) (by intro; simp) k

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {L : NNReal}
example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {θ : ℝ} (ht : 0 ≤ θ) (ht1 : θ ≤ 1) {p y q v w : E}
    (hy : y=(1-θ) • p+θ • v) (hq : q ∈ prox[(0 • h).toEReal] y)
    (hw : q=(1-θ) • p+θ • w) (z : E) :
    0 ≤ θ^2*(‖v-z‖^2-‖w-z‖^2)-‖q-y‖^2 := by
  simpa using hf.accelerated_proximal_gradient_step_potential hc hh (a:=0)
    (by norm_num) ht ht1 hy (by simpa using hq) hw z

example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a : ℝ} (ha : 0 ≤ a) {p y q v w : E} (hy : y=p)
    (hq : q ∈ prox[(a • h).toEReal] (y-a • gradient f y)) (hw : q=p) (z : E) :
    2*a*((f q+h q)-(f z+h z)-((f p+h p)-(f z+h z))) ≤ -(1-(L : ℝ)*a)*‖q-y‖^2 := by
  convert hf.accelerated_proximal_gradient_step_potential hc hh ha (θ:=0) (v:=v) (w:=w)
    (by norm_num) (by norm_num) (by simpa using hy) hq (by simpa using hw) z using 1 <;> ring

example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a : ℝ} (ha : 0 ≤ a) {p y q v w : E} (hy : y=v)
    (hq : q ∈ prox[(a • h).toEReal] (y-a • gradient f y)) (hw : q=w) (z : E) :
    2*a*((f q+h q)-(f z+h z)) ≤ (‖v-z‖^2-‖w-z‖^2)-(1-(L : ℝ)*a)*‖q-y‖^2 := by
  simpa using hf.accelerated_proximal_gradient_step_potential hc hh ha (θ:=1) (p:=p)
    (by norm_num) (by norm_num) (by simpa using hy) hq (by simpa using hw) z

example (hf : is_l_smooth_on f univ 0) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {a θ : ℕ → ℝ} (ha : ∀ k, 0 < a k) (ht : ∀ k, 0 < θ k) (ht1 : ∀ k, θ k ≤ 1) (hi : θ 0=1)
    (hr : ∀ k, (1-θ (k+1))*a (k+1)/(θ (k+1))^2 ≤ a k/(θ k)^2)
    {x y v : ℕ → E} (hy : ∀ k, y k=(1-θ k) • x k+θ k • v k)
    (hx : ∀ k, x (k+1) ∈ prox[(a k • h).toEReal] (y k-a k • gradient f (y k)))
    (hv : ∀ k, x (k+1)=(1-θ k) • x k+θ k • v (k+1))
    {z : E} (hz : IsMinOn (f+h) univ z) (k : ℕ) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z) ≤ (θ k)^2/(2*a k)*‖v 0-z‖^2 :=
  hf.accelerated_proximal_gradient_rate hc hh ha (by intro; simp) ht ht1 hi hr hy hx hv hz k

variable {f' : E → E} {x0 : E}
example (p : Nesterov_first f h f' x0) : explicitDataEquiv.symm (explicitDataEquiv p)=p := explicitDataEquiv.symm_apply_apply p
example (p : ExplicitData f h f' x0) : explicitDataEquiv (explicitDataEquiv.symm p)=p := explicitDataEquiv.apply_symm_apply p
example (p : Nesterov_first_fix_stepsize f h f' x0) : fixedDataEquiv.symm (fixedDataEquiv p)=p := fixedDataEquiv.symm_apply_apply p
example (p : FixedData f h f' x0) : fixedDataEquiv (fixedDataEquiv.symm p)=p := fixedDataEquiv.apply_symm_apply p
example (p : Nesterov_first f h f' x0) :
    (explicitDataEquiv p).x=p.x ∧ (explicitDataEquiv p).y=p.y ∧ (explicitDataEquiv p).t=p.t ∧
      (explicitDataEquiv p).γ=p.γ ∧ (explicitDataEquiv p).l=p.l := ⟨rfl,rfl,rfl,rfl,rfl⟩
example (p : Nesterov_first_fix_stepsize f h f' x0) :
    (fixedDataEquiv p).x=p.x ∧ (fixedDataEquiv p).y=p.y ∧ (fixedDataEquiv p).t=p.t ∧
      (fixedDataEquiv p).γ=p.γ ∧ (fixedDataEquiv p).l=p.l := ⟨rfl,rfl,rfl,rfl,rfl⟩
example (p : Nesterov_first_fix_stepsize f h f' x0) :
    (fixedToVariable p).x=p.x ∧ (fixedToVariable p).y=p.y ∧ (fixedToVariable p).t=p.t ∧
      (fixedToVariable p).γ=p.γ ∧ (fixedToVariable p).l=p.l := ⟨rfl,rfl,rfl,rfl,rfl⟩
example {alg : Nesterov_first f h f' x0} {z : E} (hz : IsMinOn (f+h) univ z) :
    f (alg.x 1)+h (alg.x 1)-f z-h z ≤ 1/(2*alg.t 0)*‖x0-z‖^2 := by
  simpa only [Nat.zero_add,alg.oriγ,one_pow] using Nesterov_first_converge (alg:=alg) hz 0
example {alg : Nesterov_first_fix_stepsize f h f' x0} {z : E} (hz : IsMinOn (f+h) univ z) :
    f (alg.x 1)+h (alg.x 1)-f z-h z ≤ 2*(alg.l : ℝ)/(2 : ℝ)^2*‖x0-z‖^2 := by
  simpa only [Nat.zero_add,Nat.cast_zero,zero_add] using Nesterov_first_fix_stepsize_converge (alg:=alg) hz 0
example (p : Nesterov_first_fix_stepsize f h f' x0) :
    (@instNesterov_firstOfNesterov_first_fix_stepsize E _ _ _ f h f' x0 p).t=p.t := rfl
