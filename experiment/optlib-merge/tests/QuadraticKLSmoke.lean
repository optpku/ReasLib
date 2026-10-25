import ReasLib.Analysis.KurdykaLojasiewicz.Quadratic
import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.QuadraticKL
-- A genuinely infinite trajectory: every step moves, every energy is in the
-- positive KL band, and the EReal PG interfaces prove length and same-point limits.
example : let z : ℕ → ℝ := fun n => (1/2:ℝ)^n
    let F : ℝ → EReal := fun x => ((‖x‖^2/2:ℝ):EReal)
    (∀ n, 0 < ‖z (n+1)-z n‖) ∧ (∀ n, (0:EReal) < F (z n) ∧ F (z n) < 1) ∧
      Summable (fun n => ‖z (n+1)-z n‖) ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun n => F (z n)) atTop (𝓝 (F 0)) ∧
      (0 : StrongDual ℝ ℝ) ∈ strongLimitingSubdifferential F 0 := by
  dsimp only
  let z : ℕ → ℝ := fun n => (1/2:ℝ)^n
  let f : ℝ → ℝ := fun x => ‖x‖^2/2
  have hf : is_l_smooth_on f univ 1 := is_l_smooth_on_half_norm_sq
  have hgrad (x : ℝ) : gradient f x = x := by
    change gradient (fun y : ℝ => ‖y‖^2/2) x = x
    rw [gradient_eq_deriv']
    have hd : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      convert ((hasDerivAt_id x).pow 2).div_const 2 using 1; simp only [id_eq]; ring
    simpa only [Real.norm_eq_abs,sq_abs] using hd.deriv
  have hzpos (n : ℕ) : 0 < z n := pow_pos (by norm_num) n
  have hrec (n : ℕ) : z (n+1) = z n-(1/2:ℝ)*z n := by dsimp [z];rw [pow_succ];ring
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hcompact : IsCompact (closure (range z)) :=
    hz.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert 0 (range z)) hz.isCompact_insert_range.isClosed)
  have hcluster (p : ℝ) (hc : MapClusterPt p atTop z) : p=0 := by
    obtain ⟨α,hα,hp⟩ := hc.tendsto_subseq
    exact tendsto_nhds_unique hp (hz.comp hα.tendsto_atTop)
  have hg (p : ℝ) (_ : MapClusterPt p atTop z) :
      LowerSemicontinuousAt (fun _ : ℝ => (0:EReal)) p :=
    continuous_const.continuousAt.lowerSemicontinuousAt
  have hKL (p : ℝ) (hc : MapClusterPt p atTop z) :
      HasKLAtEReal (fun u => (0:EReal)+(f u:EReal))
        (fun u => Metric.infEDist 0 (strongLimitingSubdifferential
          (fun v => (0:EReal)+(f v:EReal)) u)) p := by
    rw [hcluster p hc]
    simpa only [f,zero_add] using (hasKLAtEReal_half_norm_sq (E := ℝ))
  have hinit : ∃ r : ℝ, (0:EReal) = (r:EReal) := ⟨0,rfl⟩
  have hb (n : ℕ) : (0:EReal) ≤ (0:EReal)+(f (z n):EReal) := by
    simpa only [zero_add,EReal.coe_zero] using
      EReal.coe_le_coe (show (0:ℝ) ≤ f (z n) by dsimp [f];positivity)
  have hp (n : ℕ) : z (n+1) ∈ prox[fun _ : ℝ => (((1/2:ℝ):EReal)*(0:EReal))]
      (z n-(1/2:ℝ) • gradient f (z n)) := by
    have he : z n-(1/2:ℝ) • gradient f (z n) = z (n+1) := by
      rw [hgrad,smul_eq_mul]
      exact (hrec n).symm
    rw [he,mem_proximal_mapping_iff,isMinOn_univ_iff]
    intro y
    simp only [proximal_objective_apply,mul_zero,zero_add,sub_self,norm_zero,
      zero_pow (by norm_num : (2:ℕ) ≠ 0),EReal.coe_zero]
    exact EReal.coe_le_coe (mul_nonneg (by norm_num) (sq_nonneg ‖y-z (n+1)‖))
  have hs := hf.proximal_gradient_summable_steps_kl_ereal (g := fun _ => (0:EReal))
    (z := z) (t := fun _ => (1/2:ℝ)) (m := 1/2) (T := 1/2) (A := 0)
    (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) (by norm_num)
    hinit hb hcompact hg hKL hp
  obtain ⟨p,hconv,hvalue,hcrit⟩ := hf.proximal_gradient_tendsto_critical_kl_ereal
    (g := fun _ => (0:EReal)) (z := z) (t := fun _ => (1/2:ℝ))
    (m := 1/2) (T := 1/2) (A := 0) (by norm_num) (fun _ => le_rfl)
    (fun _ => le_rfl) (by norm_num) hinit hb hcompact hg hKL hp
  have hp0 : p=0 := tendsto_nhds_unique hconv hz
  subst p
  refine ⟨?_,?_,hs,hconv,?_,?_⟩
  · intro n
    change 0 < ‖z (n+1)-z n‖
    apply norm_pos_iff.mpr
    rw [hrec]
    intro he
    nlinarith [hzpos n]
  · intro n
    change (0:EReal) < ((‖z n‖^2/2:ℝ):EReal) ∧ ((‖z n‖^2/2:ℝ):EReal) < 1
    have hn : z n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp := hzpos n
    constructor
    · apply EReal.coe_pos.mpr
      rw [Real.norm_eq_abs,abs_of_pos hp]
      exact div_pos (sq_pos_of_pos hp) (by norm_num)
    · rw [←EReal.coe_one,EReal.coe_lt_coe_iff,Real.norm_eq_abs,abs_of_pos hp]
      nlinarith [mul_le_mul hn hn hp.le (by norm_num : (0:ℝ) ≤ 1)]
  · simpa only [zero_add] using hvalue
  · simpa only [zero_add] using hcrit
end OptlibRecovery.QuadraticKL
