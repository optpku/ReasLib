import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
import ReasLib.Analysis.KurdykaLojasiewicz.Quadratic
import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Smooth
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.PGSqrtRate
-- An actual gradient/proximal-gradient orbit for f(x)=|x|²/2 and g=0.
-- Every step is nonzero. The abstract slope is the true gradient norm.
example : let z : ℕ → ℝ := fun n => (1/2:ℝ)^n
    let f : ℝ → ℝ := fun x => ‖x‖^2/2
    (∀ n, 0 < ‖z (n+1)-z n‖) ∧
    (∀ n, z (n+1) ∈ prox[fun _ : ℝ => (0:EReal)]
      (z n-(1/2:ℝ) • gradient f (z n))) ∧
    ∃ μ, 0 < μ ∧
      let q := 36/(4*μ+36)
      0 ≤ q ∧ q < 1 ∧ (∀ n, f (z n) ≤ (1/2:ℝ)*q^n) ∧
        ∃ p, Tendsto z atTop (𝓝 p) ∧
          ∀ n, ‖z n-p‖ ≤ Real.sqrt ((1/2:ℝ)/μ)*(Real.sqrt q)^n/(1-Real.sqrt q) := by
  dsimp only
  let z : ℕ → ℝ := fun n => (1/2:ℝ)^n
  let f : ℝ → ℝ := fun x => ‖x‖^2/2
  let e : ℕ → ℝ := fun n => (z n)^2/2
  have hp (n : ℕ) : 0 < z n := pow_pos (by norm_num) n
  have hr (n : ℕ) : z (n+1)=z n/2 := by dsimp [z];rw [pow_succ];ring
  have hd (n : ℕ) : dist (z (n+1)) (z n)=z n/2 := by
    rw [Real.dist_eq,hr]
    have hh : z n/2-z n=-(z n/2) := by ring
    rw [hh,abs_neg,abs_of_pos (div_pos (hp n) (by norm_num))]
  have hgrad (x : ℝ) : gradient f x=x := by
    rw [gradient_eq_deriv']
    have hh : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      convert ((hasDerivAt_id x).pow 2).div_const 2 using 1
      simp only [id_eq];ring
    simpa only [f,Real.norm_eq_abs,sq_abs] using hh.deriv
  have hKL (n : ℕ) (_ : 0 < e (n+1)) :
      1 ≤ ENNReal.ofReal (2/(2*Real.sqrt (e (n+1))))*
        ENNReal.ofReal ‖gradient f (z (n+1))‖ := by
    have hs : 0 < Real.sqrt (e (n+1)) := Real.sqrt_pos.mpr (by dsimp [e];positivity)
    have hle : Real.sqrt (e (n+1)) ≤ z (n+1) := by
      calc
        _ ≤ Real.sqrt ((z (n+1))^2) := Real.sqrt_le_sqrt (by dsimp [e];nlinarith [sq_nonneg (z (n+1))])
        _ = _ := Real.sqrt_sq (hp _).le
    have hc : (2:ℝ)/(2*Real.sqrt (e (n+1)))=1/Real.sqrt (e (n+1)) := by ring
    rw [hgrad,Real.norm_eq_abs,abs_of_pos (hp _),hc,←ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal,one_div,mul_comm,←div_eq_mul_inv]
    exact (one_le_div hs).mpr hle
  have hmove (n : ℕ) : 0 < ‖z (n+1)-z n‖ := by
    rw [←dist_eq_norm,hd]
    exact div_pos (hp n) (by norm_num)
  have hprox (n : ℕ) : z (n+1) ∈ prox[fun _ : ℝ => (0:EReal)]
      (z n-(1/2:ℝ) • gradient f (z n)) := by
    have heq : z n-(1/2:ℝ) • gradient f (z n)=z (n+1) := by rw [hgrad,smul_eq_mul,hr];ring
    rw [heq,mem_proximal_mapping_iff,isMinOn_univ_iff]
    intro y
    simp only [proximal_objective_apply,zero_add,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,EReal.coe_zero]
    change (0:EReal) ≤ (((1/2:ℝ)*‖y-z (n+1)‖^2:ℝ):EReal)
    exact EReal.coe_le_coe (mul_nonneg (by norm_num) (sq_nonneg ‖y-z (n+1)‖))
  have hD (x : ℝ) : HasFDerivAt f (toDualMap ℝ ℝ x) x := by
    have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1/2:ℝ)
    convert hh using 1
    · funext y
      change ‖y‖^2/2=(1/2:ℝ)*‖y‖^2
      ring
    · apply ContinuousLinearMap.ext
      intro y
      simp only [two_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,toDualMap_apply_apply]
      change inner ℝ x y=(1/2:ℝ)*(inner ℝ x y+inner ℝ x y)
      ring
  have hsigma (x : ℝ) : Metric.infEDist (0 : StrongDual ℝ ℝ)
      (strongLimitingSubdifferential (fun y => (f y:EReal)) x) =
      ENNReal.ofReal ‖gradient f x‖ := by
    have hh : strongLimitingSubdifferential (fun y => (f y:EReal)) x={toDualMap ℝ ℝ x} := by
      rw [strongLimitingSubdifferential_coe]
      exact strongLimitingSubdifferentialAt_eq_singleton_of_hasFDerivAt
        (Eventually.of_forall hD) (toDualMap ℝ ℝ).continuous.continuousAt
    rw [hh,Metric.infEDist_singleton,edist_dist,dist_zero_left,(toDualMap ℝ ℝ).norm_map,hgrad]
  have hrate := (is_l_smooth_on_half_norm_sq (E := ℝ)).proximal_gradient_geometric_rate_ereal
    (g := fun _ => (0:EReal)) (z := z) (t := fun _ => (1/2:ℝ)) (u := e)
    (m := 1/2) (T := 1/2) (A := 2) (ℓ := 0)
    (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl) (by norm_num) (by norm_num)
    (fun n => by simp only [f,e,zero_add,Real.norm_eq_abs,sq_abs])
    (fun n => by dsimp [e];positivity)
    (fun n hn => by
      simp only [zero_add,sub_zero]
      change 1 ≤ ENNReal.ofReal (2/(2*Real.sqrt (e (n+1))))*
        Metric.infEDist 0 (strongLimitingSubdifferential (fun v => (f v:EReal)) (z (n+1)))
      rw [hsigma]
      exact hKL n hn)
    (fun n => by simpa only [mul_zero] using hprox n)
  refine ⟨hmove,hprox,(1/2:ℝ),?_⟩
  norm_num [f,e,z,Real.norm_eq_abs,sq_abs] at hrate ⊢
  exact hrate
end OptlibRecovery.PGSqrtRate
