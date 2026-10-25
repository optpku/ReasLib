import ReasLib
import experiment.«optlib-merge».tests.PGRecovery
noncomputable section
open Set InnerProductSpace
open OptlibRecovery.PG
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

example {f h:E→ℝ} {L:NNReal} (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0 ≤ a)
    {x y:E} (hy:y ∈ prox[(a • h).toEReal] (x-a • gradient f x)) (z:E) :
    2*a*((f y+h y)-(f z+h z)) ≤ ‖x-z‖^2-‖y-z‖^2-(1-(L:ℝ)*a)*‖y-x‖^2 :=
  hf.proximal_gradient_step_potential hfc hhc ha hy z

example {f h:E→ℝ} {L:NNReal} (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0<a) (hs:(L:ℝ)*a ≤ 1)
    {x:ℕ→E} (hu:∀k,x (k+1) ∈ prox[(a • h).toEReal] (x k-a • gradient f (x k))) (k:ℕ) (z:E) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z) ≤ 1/(2*((k:ℝ)+1)*a)*‖x 0-z‖^2 :=
  hf.proximal_gradient_rate hfc hhc ha hs hu k z

example {f h:E→ℝ} {L:NNReal} (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {x y:E}
    (hy:y ∈ prox[((0:ℝ) • h).toEReal] x) (z:E) :
    0 ≤ ‖x-z‖^2-‖y-z‖^2-‖y-x‖^2 := by
  simpa only [zero_mul,mul_zero,sub_zero,zero_smul,one_mul] using
    hf.proximal_gradient_step_potential hfc hhc (a:=0) le_rfl (by simpa using hy) z

example {f h:E→ℝ} (hf:is_l_smooth_on f univ 0) (hfc:ConvexOn ℝ univ f)
    (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0<a) {x:ℕ→E}
    (hu:∀k,x (k+1) ∈ prox[(a • h).toEReal] (x k-a • gradient f (x k))) (k:ℕ) (z:E) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z) ≤ 1/(2*((k:ℝ)+1)*a)*‖x 0-z‖^2 :=
  hf.proximal_gradient_rate hfc hhc ha (by simp) hu k z

example {f h:E→ℝ} {f':E→E} {x₀:E} (p:proximal_gradient_method f h f' x₀) :
    explicitDataEquiv.symm (explicitDataEquiv p)=p := explicitDataEquiv.left_inv p

example {f h:E→ℝ} {f':E→E} {x₀:E} (p:ExplicitData f h f' x₀) :
    explicitDataEquiv (explicitDataEquiv.symm p)=p := explicitDataEquiv.right_inv p

example {f h:E→ℝ} {f':E→E} {x₀:E} (p:proximal_gradient_method f h f' x₀) :
    (explicitDataEquiv p).x=p.x ∧ (explicitDataEquiv p).t=p.t ∧
      (explicitDataEquiv p).xm=p.xm ∧ (explicitDataEquiv p).L=p.L := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example [ProperSpace E] {f h:E→ℝ} {f':E→E} {x₀:E}
    {alg:proximal_gradient_method f h f' x₀} (k:ℕ+) :
    (f (alg.x k)+h (alg.x k)-f alg.xm-h alg.xm) ≤ 1/(2*k*alg.t)*‖x₀-alg.xm‖^2 :=
  proximal_gradient_method_converge k

example [ProperSpace E] {f h:E→ℝ} {f':E→E} {x₀:E}
    {alg:proximal_gradient_method f h f' x₀} (ht:alg.t=1/(alg.L:ℝ)) (k:ℕ+) :
    (f (alg.x k)+h (alg.x k)-f alg.xm-h alg.xm) ≤ (alg.L:ℝ)/(2*k)*‖x₀-alg.xm‖^2 :=
  lasso_shaped_rate ht k

example {f h:E→ℝ} {f':E→E} {x₀:E} (p:ExplicitData f h f' x₀) (k:ℕ) :
    p.x (k+1) ∈ prox[(p.t • h).toEReal] (p.x k-p.t • gradient f (p.x k)) := p.update k
