import ReasLib
import experiment.«optlib-merge».tests.NesterovSmoothRecovery
noncomputable section
open Set InnerProductSpace
open OptlibRecovery.NesterovSmooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < (L : ℝ))
    {p y q v w : E} (hy : y = p) (hq : q = y-(1/(L : ℝ)) • gradient f y) (hw : q = p) (z : E) :
    f q-f z-(f p-f z) ≤ 0 := by
  simpa using hf.accelerated_gradient_step_potential hc hL (θ:=0) (v:=v) (w:=w) (by norm_num) (by norm_num)
    (by simpa using hy) hq (by simpa using hw) z

example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < (L : ℝ))
    {p y q v w : E} (hy : y = v) (hq : q = y-(1/(L : ℝ)) • gradient f y) (hw : q = w) (z : E) :
    f q-f z ≤ (L : ℝ)/2*(‖v-z‖^2-‖w-z‖^2) := by
  simpa using hf.accelerated_gradient_step_potential hc hL (θ:=1) (by norm_num) (by norm_num)
    (p:=p) (by simpa using hy) hq (by simpa using hw) z

example (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < (L : ℝ))
    {θ : ℕ → ℝ} (hp : ∀ k, 0 < θ (k+1)) (hle : ∀ k, θ (k+1) ≤ 1) (hi : θ 1=1)
    (hr : ∀ k, (1-θ (k+2))/(θ (k+2))^2 ≤ 1/(θ (k+1))^2)
    {x y v : ℕ → E} (hy : ∀ k, y k=(1-θ (k+1)) • x k+θ (k+1) • v k)
    (hx : ∀ k, x (k+1)=y k-(1/(L : ℝ)) • gradient f (y k))
    (hv : ∀ k, x (k+1)=(1-θ (k+1)) • x k+θ (k+1) • v (k+1))
    {z : E} (hz : IsMinOn f univ z) (k : ℕ) :
    f (x (k+1))-f z ≤ (L : ℝ)/2*(θ (k+1))^2*‖v 0-z‖^2 :=
  hf.accelerated_gradient_rate hc hL hp hle hi hr hy hx hv hz k

variable {f' : E → E} {γ : ℕ+ → ℝ} {x₀ : E}
example (p : Nesterov f f' γ x₀) : explicitDataEquiv.symm (explicitDataEquiv p)=p :=
  explicitDataEquiv.symm_apply_apply p
example (p : ExplicitData f f' γ x₀) : explicitDataEquiv (explicitDataEquiv.symm p)=p :=
  explicitDataEquiv.apply_symm_apply p
example (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).x=p.x := rfl
example (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).y=p.y := rfl
example (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).v=p.v := rfl
example (p : Nesterov f f' γ x₀) : (explicitDataEquiv p).l=p.l := rfl
example (p : ExplicitData f f' γ x₀) {k : ℕ+} (hk : γ k=0) : p.v k=p.x (k-1) := by
  simpa only [hk, div_zero, zero_smul, add_zero] using p.update3 k
example {alg : Nesterov f f' γ x₀} {z : E} (hc : ConvexOn ℝ univ f)
    (hg : ∀ k : ℕ+, γ k=2/(k+1)) :
    f (alg.x 1)-f z ≤ (alg.l : ℝ)/2*(‖alg.v 0-z‖^2-‖alg.v 1-z‖^2) := by
  have h := one_iter (alg:=alg) (xm:=z) hc hg 1
  simpa only [alg.initial1, sub_self, zero_mul, sub_zero, one_pow, mul_one, PNat.one_coe, Nat.sub_self] using h
example {alg : Nesterov f f' γ x₀} {z : E} (hc : ConvexOn ℝ univ f)
    (hg : ∀ k : ℕ+, γ k=2/(k+1)) (hz : IsMinOn f univ z)
    (hr : ∀ k : ℕ+, (1-γ k)/(γ k)^2 ≤ 1/(γ (k-1))^2) :
    f (alg.x 1)-f z ≤ 2*(alg.l : ℝ)/((1+1)^2)*‖x₀-z‖^2 :=
  by simpa using nesterov_algorithm_smooth (alg:=alg) hc hg hz hr 1
