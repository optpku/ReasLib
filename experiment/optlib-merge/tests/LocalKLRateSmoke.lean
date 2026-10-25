import ReasLib.Optimization.Algorithms.BCD.Convergence
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Smooth
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.LocalRate

-- The prefix violates descent: energy jumps from -7 to 0. The theorem needs
-- only the tail starting at 1, and includes the zero-rate/zero-energy boundary.
example : ∃ p : ℝ, Tendsto (fun n : ℕ => if n=0 then 12 else 0) atTop (𝓝 p) := by
  have h := tendsto_geometric_of_sqrt_kl_descent_tail
    (z := fun n : ℕ => if n=0 then (12:ℝ) else 0)
    (e := fun n : ℕ => if n=0 then (-7:ℝ) else 0)
    (slope := fun _ => 0) (μ := 1) (β := 0) (A := 2) 1
    (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by simp [show n≠0 by omega])
    (fun n hn => by simp [show n≠0 by omega])
    (fun _ _ => by simp) (fun n _ hn => by simp at hn)
  exact h.2.2.2.imp (fun _ hp => hp.1)

abbrev P := WithLp 2 (ℝ × ℝ)
def energy (w : P) : ℝ := ‖w‖^2/2
def orbit (n : ℕ) : P := WithLp.toLp 2 ((1/2:ℝ)^n,(2/3:ℝ)^n)

private theorem hg (w : P) : HasGradientAt energy w w := by
  simpa [energy,div_eq_mul_inv,mul_comm] using
    hasGradientAt_const_mul_norm_sub_sq (1/2:ℝ) (0:P) w
private theorem hgrad (w : P) : gradient energy w=w := (hg w).gradient

private theorem slice₁ (y x : ℝ) :
    gradient (fun u : ℝ => energy (WithLp.toLp 2 (u,y))) x=x := by
  have hd : HasDerivAt (fun u : ℝ => (u^2+y^2)/2) x x := by
    convert (((hasDerivAt_id x).pow 2).add_const (y^2)).div_const 2 using 1
    simp
  rw [gradient_eq_deriv']
  simpa [energy,WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] using hd.deriv
private theorem slice₂ (x y : ℝ) :
    gradient (fun v : ℝ => energy (WithLp.toLp 2 (x,v))) y=y := by
  have hd : HasDerivAt (fun v : ℝ => (x^2+v^2)/2) y y := by
    convert (((hasDerivAt_id y).pow 2).const_add (x^2)).div_const 2 using 1
    simp
  rw [gradient_eq_deriv']
  simpa [energy,WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] using hd.deriv

private theorem zero_prox (x : ℝ) : x ∈ prox[fun _ : ℝ => (0:EReal)] x := by
  rw [mem_proximal_mapping_iff,isMinOn_univ_iff]
  intro y
  simp only [proximal_objective_apply,zero_add,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,EReal.coe_zero]
  exact EReal.coe_le_coe (mul_nonneg (by norm_num) (sq_nonneg ‖y-x‖))

theorem actual_orbit : BCD.IsOrbit (fun _ : ℝ => 0) (fun _ : ℝ => 0) energy
    (fun _ => 1/2) (fun _ => 1/3) orbit := by
  constructor <;> intro k
  · simp only [orbit,WithLp.fst,WithLp.snd,WithLp.ofLp_toLp,slice₁]
    have he : (1/2:ℝ)^k-(1/2:ℝ) • (1/2:ℝ)^k=(1/2:ℝ)^(k+1) := by
      simp only [smul_eq_mul,pow_succ];ring
    rw [he]
    simpa only [Function.toEReal,Function.comp_def,Pi.smul_apply,smul_eq_mul,mul_zero,EReal.coe_zero] using zero_prox ((1/2:ℝ)^(k+1))
  · simp only [orbit,WithLp.fst,WithLp.snd,WithLp.ofLp_toLp,slice₂]
    have he : (2/3:ℝ)^k-(1/3:ℝ) • (2/3:ℝ)^k=(2/3:ℝ)^(k+1) := by
      simp only [smul_eq_mul,pow_succ];ring
    rw [he]
    simpa only [Function.toEReal,Function.comp_def,Pi.smul_apply,smul_eq_mul,mul_zero,EReal.coe_zero] using zero_prox ((2/3:ℝ)^(k+1))

theorem every_step_moves (n : ℕ) : 0 < ‖orbit (n+1)-orbit n‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hh : (1/2:ℝ)^n*(1/2)-(1/2:ℝ)^n=0 := by
    simpa only [orbit,WithLp.sub_fst,WithLp.fst,WithLp.ofLp_toLp,WithLp.zero_fst,pow_succ] using congrArg WithLp.fst h
  have hn : (1/2:ℝ)^n≠0 := pow_ne_zero _ (by norm_num)
  exact hn (by nlinarith [hh])

-- The initial point lies outside the neighbourhood used below: the rate
-- consumer really uses eventual entry rather than an orbit-wide KL premise.
theorem initial_outside_local_ball : orbit 0 ∉ Metric.ball (0:P) 1 := by
  intro h
  have hh : ‖orbit 0‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using h
  have hfst := WithLp.norm_fst_le ℝ (orbit 0)
  norm_num [orbit] at hfst
  have hh' : ‖WithLp.toLp 2 ((1:ℝ),(1:ℝ))‖ < 1 := by simpa [orbit] using hh
  linarith

private theorem energy_KL (w : P) (hpos : 0 < energy w) :
    1 ≤ ENNReal.ofReal (2/(2*Real.sqrt (energy w)))*
      Metric.infEDist 0 (innerProductLimitingSubdifferentialAt energy w) := by
  have hsingle : innerProductLimitingSubdifferentialAt energy w={w} := by
    exact innerProductLimitingSubdifferentialAt_eq_singleton
      (fun y => by simpa only [toDual_apply_eq_toDualMap_apply] using (hg y).hasFDerivAt)
      continuousAt_id
  have hs : 0 < Real.sqrt (energy w) := Real.sqrt_pos.mpr hpos
  have hle : Real.sqrt (energy w) ≤ ‖w‖ := by
    calc
      _ ≤ Real.sqrt (‖w‖^2) := Real.sqrt_le_sqrt (by dsimp [energy];nlinarith [sq_nonneg ‖w‖])
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  rw [hsingle,Metric.infEDist_singleton,edist_dist,dist_zero_left,
    ←ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal]
  have he : (2:ℝ)/(2*Real.sqrt (energy w))=1/Real.sqrt (energy w) := by ring
  rw [he,one_div,mul_comm,←div_eq_mul_inv]
  exact (one_le_div hs).mpr hle

-- All assumptions are proved for a genuine infinite BCD orbit; both blocks
-- move at every step and use unequal steps. The KL data are supplied only on
-- a neighbourhood and positive energy band near the same limit.
theorem actual_BCD_local_geometric_rate :
    ∃ μ β : ℝ, 0 < μ ∧ 0 < β ∧
      let r := (2:ℝ)^2*β^2/(4*μ+2^2*β^2)
      0 ≤ r ∧ r < 1 ∧ ∃ N : ℕ,
        (∀ n, energy (orbit (N+n)) ≤ energy (orbit N)*r^n) ∧
        ∀ n, ‖orbit (N+n)‖ ≤ Real.sqrt (energy (orbit N)/μ)*
          (Real.sqrt r)^n/(1-Real.sqrt r) := by
  have hp : Tendsto orbit atTop (𝓝 (0:P)) := by
    have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1)
    simpa only [orbit,WithLp.toLp_zero] using
      ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto ((0:ℝ),0)).comp (h₁.prodMk_nhds h₂)
  have hH : Differentiable ℝ energy := fun w => (hg w).differentiableAt
  have hLip : LipschitzWith 1 (gradient energy) := by
    convert (LipschitzWith.id : LipschitzWith 1 (fun w : P => w)) using 1
    exact funext hgrad
  have hobj : BCD.objective (fun _ : ℝ => 0) (fun _ : ℝ => 0) energy=energy := by
    funext w;simp [BCD.objective]
  have hzero : energy (0:P)=0 := by simp [energy]
  have h := actual_orbit.geometric_tail_of_tendsto_of_block_steps
    (m := 1/3) (T := 1/2) (A := 2) (η := 1) (p := 0) (U := Metric.ball 0 1)
    hH hLip (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
    continuous_const.continuousAt.lowerSemicontinuousAt continuous_const.continuousAt.lowerSemicontinuousAt
    hp (Metric.ball_mem_nhds _ (by norm_num)) (by norm_num) (by norm_num)
    (fun w _ hw _ => by
      simpa only [hobj,hzero,sub_zero] using energy_KL w (by simpa only [hobj,hzero] using hw))
  simpa only [hobj,hzero,sub_zero] using h

end OptlibRecovery.LocalRate
