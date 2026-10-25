import experiment.«optlib-merge».tests.NesterovSmoothDataRecovery
noncomputable section
set_option linter.unusedSectionVars false
open Set InnerProductSpace
namespace OptlibRecovery.NesterovSmooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {f' : E → E} {xm x₀ : E} {γ : ℕ+ → ℝ} {alg : Nesterov f f' γ x₀}

private theorem weight_pos (hg : ∀ k : ℕ+, γ k = 2/(k+1)) (k : ℕ+) : 0 < γ k := by
  rw [hg]; positivity
private theorem weight_le_one (hg : ∀ k : ℕ+, γ k = 2/(k+1)) (k : ℕ+) : γ k ≤ 1 := by
  rw [hg, div_le_iff₀ (by positivity : 0 < (k : ℝ)+1)]
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast k.pos
  linarith
private theorem affine_update (p : ExplicitData f f' γ x₀) {k : ℕ+} (hγ : γ k ≠ 0) :
    p.x k = (1-γ k) • p.x (k-1) + γ k • p.v k := by
  rw [p.update3 k, smul_add, smul_smul, one_div, mul_inv_cancel₀ hγ, one_smul]
  module

lemma one_iter (hfun : ConvexOn ℝ univ f) (hg : ∀ k : ℕ+, γ k = 2/(k+1)) :
    ∀ k : ℕ+, f (alg.x k)-f xm-(1-γ k)*(f (alg.x (k-1))-f xm) ≤
      (alg.l : ℝ)*(γ k)^2/2*(‖alg.v (k-1)-xm‖^2-‖alg.v k-xm‖^2) := by
  intro k
  let p := explicitDataEquiv alg
  have hL : 0 < (p.l : ℝ) := p.hl
  exact p.smooth.accelerated_gradient_step_potential hfun hL
    (weight_pos hg k).le (weight_le_one hg k) (p.update1 k) (p.update2 k)
    (affine_update p (weight_pos hg k).ne') xm

theorem nesterov_algorithm_smooth (hfun : ConvexOn ℝ univ f)
    (hg : ∀ k : ℕ+, γ k = 2/(k+1)) (min : IsMinOn f univ xm)
    (con : ∀ k : ℕ+, (1-γ k)/(γ k)^2 ≤ 1/(γ (k-1))^2) :
    ∀ k : ℕ+, f (alg.x k)-f xm ≤ 2*(alg.l : ℝ)/((k+1)^2)*‖x₀-xm‖^2 := by
  let p := explicitDataEquiv alg
  let θ := fun n : ℕ => γ n.toPNat'
  let y := fun n : ℕ => p.y (n+1).toPNat'
  have hco (n : ℕ) : ((n+1).toPNat' : ℕ) = n+1 := PNat.toPNat'_coe (by omega)
  have hco2 (n : ℕ) : ((n+2).toPNat' : ℕ) = n+2 := PNat.toPNat'_coe (by omega)
  have hpred (n : ℕ) : ((n+2).toPNat'-1 : ℕ+) = (n+1).toPNat' := by
    have hlt : (1 : ℕ+) < (n+2).toPNat' := by
      rw [← PNat.coe_lt_coe, hco2]; simp
    apply PNat.eq
    rw [PNat.sub_coe, if_pos hlt, PNat.one_coe, hco2, hco]
    omega
  have hrec (n : ℕ) : (1-θ (n+2))/(θ (n+2))^2 ≤ 1/(θ (n+1))^2 := by
    simpa only [θ, hpred] using con (n+2).toPNat'
  have hy (n : ℕ) : y n = (1-θ (n+1)) • p.x n + θ (n+1) • p.v n := by
    simpa only [y, θ, hco, Nat.add_sub_cancel] using p.update1 (n+1).toPNat'
  have hx (n : ℕ) : p.x (n+1) = y n-(1/(p.l : ℝ)) • gradient f (y n) := by
    simpa only [y, hco] using p.update2 (n+1).toPNat'
  have hv (n : ℕ) : p.x (n+1) = (1-θ (n+1)) • p.x n + θ (n+1) • p.v (n+1) := by
    simpa only [θ, hco, Nat.add_sub_cancel] using affine_update p (weight_pos hg (n+1).toPNat').ne'
  have hr := p.smooth.accelerated_gradient_rate hfun (show 0 < (p.l : ℝ) from p.hl)
    (fun n => weight_pos hg (n+1).toPNat') (fun n => weight_le_one hg (n+1).toPNat')
    (show θ 1 = 1 from p.initial1) hrec hy hx hv min
  intro k
  have hb := hr ((k : ℕ)-1)
  have hk : (k : ℕ)-1+1 = (k : ℕ) := Nat.sub_add_cancel k.pos
  rw [hk] at hb
  simp only [θ, PNat.coe_toPNat', hg k, p.initial2] at hb
  have he : (p.l : ℝ)/2*(2/((k : ℝ)+1))^2 = 2*(alg.l : ℝ)/((k+1)^2) := by
    change (alg.l : ℝ)/2*(2/((k : ℝ)+1))^2 = _
    field_simp
  rw [he] at hb
  exact hb
end OptlibRecovery.NesterovSmooth
