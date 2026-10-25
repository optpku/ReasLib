import experiment.«optlib-merge».tests.NesterovFirstDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.NesterovFirst
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {f' : E → E} {x0 xm : E}

theorem Nesterov_first_converge {alg : Nesterov_first f h f' x0}
    (minφ : IsMinOn (f+h) univ xm) :
    ∀ k, f (alg.x (k+1))+h (alg.x (k+1))-f xm-h xm ≤
      (alg.γ k)^2/(2*alg.t k)*‖x0-xm‖^2 := by
  let p := explicitDataEquiv alg
  let v : ℕ → E | 0 => p.x 0 | n+1 => p.x n+(1/p.γ n) • (p.x (n+1)-p.x n)
  have hv (n : ℕ) : p.x (n+1)=(1-p.γ n) • p.x n+p.γ n • v (n+1) := by
    dsimp [v]
    rw [smul_add, smul_smul, one_div, mul_inv_cancel₀ (p.γbound n).1.ne', one_smul]
    module
  have hy (n : ℕ) : p.y n=(1-p.γ n) • p.x n+p.γ n • v n := by
    cases n with
    | zero => simpa only [p.oriγ, sub_self, zero_smul, one_smul, zero_add, v] using p.oriy
    | succ n =>
      have hu := p.update1 ⟨n+1, Nat.succ_pos n⟩
      simp only [PNat.mk_coe, Nat.add_sub_cancel] at hu
      rw [hu]
      dsimp [v]
      have he : p.γ (n+1)*(1-p.γ n)/p.γ n=p.γ (n+1)/p.γ n-p.γ (n+1) := by
        field_simp [(p.γbound n).1.ne']
      rw [he, div_eq_mul_inv, one_div]
      module
  have ha (n : ℕ) : 0 < p.t n := (p.tbound n).1
  have hstep (n : ℕ) : (p.l : ℝ)*p.t n ≤ 1 := by
    have hL : 0 < (p.l : ℝ) := p.hl
    have hn := (le_div_iff₀ hL).mp (p.tbound n).2
    nlinarith
  have hrec (n : ℕ) : (1-p.γ (n+1))*p.t (n+1)/(p.γ (n+1))^2 ≤ p.t n/(p.γ n)^2 := by
    simpa only [PNat.mk_coe, Nat.add_sub_cancel] using p.cond ⟨n+1, Nat.succ_pos n⟩
  have hr := p.smooth.accelerated_proximal_gradient_rate p.convf p.convh ha hstep
    (fun n => (p.γbound n).1) (fun n => (p.γbound n).2) p.oriγ hrec hy p.update2 hv minφ
  intro k
  have hb := hr k
  change (f (p.x (k+1))+h (p.x (k+1)))-(f xm+h xm) ≤ _ at hb
  have hv0 : v 0=p.x 0 := rfl
  rw [hv0, p.initial] at hb
  change (f (alg.x (k+1))+h (alg.x (k+1)))-(f xm+h xm) ≤
    (alg.γ k)^2/(2*alg.t k)*‖x0-xm‖^2 at hb
  nlinarith [hb]

theorem Nesterov_first_fix_stepsize_converge {alg : Nesterov_first_fix_stepsize f h f' x0}
    (minφ : IsMinOn (f+h) univ xm) :
    ∀ k : ℕ, f (alg.x (k+1))+h (alg.x (k+1))-f xm-h xm ≤
      2*(alg.l : ℝ)/((k : ℝ)+2)^2*‖x0-xm‖^2 := by
  intro k
  have hb := Nesterov_first_converge (alg:=fixedToVariable alg) minφ k
  change f (alg.x (k+1))+h (alg.x (k+1))-f xm-h xm ≤
    (alg.γ k)^2/(2*alg.t k)*‖x0-xm‖^2 at hb
  rw [alg.γeq k, alg.teq k] at hb
  have he : (2/(2+(k : ℝ)))^2/(2*(1/(alg.l : ℝ)))=2*(alg.l : ℝ)/((k : ℝ)+2)^2 := by
    field_simp
    ring
  rw [he] at hb
  exact hb
end OptlibRecovery.NesterovFirst
