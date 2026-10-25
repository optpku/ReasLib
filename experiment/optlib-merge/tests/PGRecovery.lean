import experiment.«optlib-merge».tests.PGDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.PG
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
variable {f h:E→ℝ} {f':E→E} {x₀:E} {alg:proximal_gradient_method f h f' x₀}

theorem proximal_gradient_method_converge : ∀(k:ℕ+),
    (f (alg.x k)+h (alg.x k)-f alg.xm-h alg.xm) ≤ 1/(2*k*alg.t)*‖x₀-alg.xm‖^2 := by
  intro k
  let p := explicitDataEquiv alg
  have hstep : (p.L:ℝ)*p.t ≤ 1 := by
    have hp := (le_div_iff₀ p.hL).mp p.step
    nlinarith
  have hr := p.smooth.proximal_gradient_rate p.fconv p.hconv p.tpos hstep p.update
    ((k:ℕ)-1) p.xm
  have hk : (k:ℕ)-1+1=(k:ℕ) := Nat.sub_add_cancel (by exact k.pos)
  have hkcast : (((k:ℕ)-1:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast hk
  rw [hk,hkcast,p.ori] at hr
  dsimp [p] at hr
  simp only [explicitDataEquiv_x,explicitDataEquiv_xm,explicitDataEquiv_t] at hr
  nlinarith [hr]

-- This consumer matches the later LASSO instance's reciprocal-step coefficient and projections.
theorem lasso_shaped_rate (ht:alg.t=1/(alg.L:ℝ)) (k:ℕ+) :
    (f (alg.x k)+h (alg.x k)-f alg.xm-h alg.xm) ≤ (alg.L:ℝ)/(2*k)*‖x₀-alg.xm‖^2 := by
  have hL : (alg.L:ℝ)≠0 := ne_of_gt alg.hL
  have hk : (k:ℝ)≠0 := by exact_mod_cast k.ne_zero
  have hr := proximal_gradient_method_converge (alg:=alg) k
  rw [ht] at hr
  convert hr using 1; field_simp
end OptlibRecovery.PG
