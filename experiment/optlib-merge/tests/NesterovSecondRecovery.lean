import experiment.«optlib-merge».tests.NesterovSecondDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.NesterovSecond
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {f' : E → E} {x0 xm : E}

theorem Nesterov_second_convergence {alg : Nesterov_second f h f' x0}
    (minφ : IsMinOn (f+h) univ xm) :
    ∀ k : ℕ, f (alg.x (k+1))+h (alg.x (k+1))-f xm-h xm ≤
      (alg.γ (k+1))^2/(2*alg.t (k+1))*‖x0-xm‖^2 := by
  let p := explicitDataEquiv alg
  let y := fun n : ℕ => p.z ⟨n+1, Nat.succ_pos n⟩
  have hy (n : ℕ) : y n=(1-p.γ (n+1)) • p.x n+p.γ (n+1) • p.y n := by
    simpa only [y, PNat.mk_coe, Nat.add_sub_cancel] using p.update1 ⟨n+1, Nat.succ_pos n⟩
  have hv (n : ℕ) : p.y (n+1) ∈ prox[((p.t (n+1)/p.γ (n+1)) • h).toEReal]
      (p.y n-(p.t (n+1)/p.γ (n+1)) • gradient f (y n)) := by
    simpa only [y, PNat.mk_coe, Nat.add_sub_cancel] using p.update2 ⟨n+1, Nat.succ_pos n⟩
  have hx (n : ℕ) : p.x (n+1)=(1-p.γ (n+1)) • p.x n+p.γ (n+1) • p.y (n+1) := by
    simpa only [PNat.mk_coe, Nat.add_sub_cancel] using p.update3 ⟨n+1, Nat.succ_pos n⟩
  have ha (n : ℕ) : 0 < p.t (n+1) := (p.tbound (n+1)).1
  have hstep (n : ℕ) : (p.l : ℝ)*p.t (n+1) ≤ 1 := by
    have hL : 0 < (p.l : ℝ) := p.hl
    have hn := (le_div_iff₀ hL).mp (p.tbound (n+1)).2
    nlinarith
  have hrec (n : ℕ) : (1-p.γ (n+2))*p.t (n+2)/(p.γ (n+2))^2 ≤ p.t (n+1)/(p.γ (n+1))^2 := by
    simpa only [PNat.mk_coe] using p.cond ⟨n+1, Nat.succ_pos n⟩
  have hr := p.smooth.averaged_proximal_gradient_rate p.convf p.convh ha hstep
    (fun n => (p.γbound (n+1)).1) (fun n => (p.γbound (n+1)).2) p.oriγ hrec hy hv hx minφ
  intro k
  have hb := hr k
  rw [p.oriy, ← p.initial] at hb
  change (f (alg.x (k+1))+h (alg.x (k+1)))-(f xm+h xm) ≤
    (alg.γ (k+1))^2/(2*alg.t (k+1))*‖x0-xm‖^2 at hb
  nlinarith [hb]

theorem Nesterov_second_fix_stepsize_converge {alg : Nesterov_second_fix_stepsize f h f' x0}
    (minφ : IsMinOn (f+h) univ xm) :
    ∀ k : ℕ, f (alg.x (k+1))+h (alg.x (k+1))-f xm-h xm ≤
      2*(alg.l : ℝ)/((k : ℝ)+2)^2*‖x0-xm‖^2 := by
  intro k
  have hb := Nesterov_second_convergence (alg:=fixedToVariable alg) minφ k
  change f (alg.x (k+1))+h (alg.x (k+1))-f xm-h xm ≤
    (alg.γ (k+1))^2/(2*alg.t (k+1))*‖x0-xm‖^2 at hb
  rw [alg.γeq (k+1), alg.teq (k+1), if_neg (Nat.succ_ne_zero k)] at hb
  norm_num only [Nat.cast_add, Nat.cast_one] at hb
  have he : (2/(1+((k : ℝ)+1)))^2/(2*(1/(alg.l : ℝ)))=2*(alg.l : ℝ)/((k : ℝ)+2)^2 := by
    field_simp
    ring
  rw [he] at hb
  exact hb
end OptlibRecovery.NesterovSecond
