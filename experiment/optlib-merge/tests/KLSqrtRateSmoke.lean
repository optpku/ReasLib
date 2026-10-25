import ReasLib.Analysis.KurdykaLojasiewicz.Convergence
import ReasLib.Analysis.KurdykaLojasiewicz.Quadratic
import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.KLSqrtRate
-- A zero relative-error constant allows a nonzero initial step followed by
-- exact energy termination. No division by that constant is permissible.
example : let e : ℕ → ℝ := fun n => if n=0 then 1 else 0
    let d : ℕ → ℝ := fun n => if n=0 then 1 else 0
    (∀ n, e n ≤ e 0*(0:ℝ)^n) ∧ ∀ n, d n ≤ Real.sqrt (e 0)*(Real.sqrt 0)^n := by
  dsimp only
  have h := geometric_bounds_of_sqrt_kl_descent
    (e := fun n => if n=0 then 1 else 0) (d := fun n => if n=0 then 1 else 0)
    (slope := fun _ => 0) (μ := 1) (β := 0) (A := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n => by dsimp only;split_ifs <;> norm_num) (fun n => by dsimp only;split_ifs <;> norm_num)
    (fun n => by cases n <;> simp) (fun _ => by simp)
    (fun n hn => by simp at hn)
  simpa using h.2.2

-- An actual gradient/proximal-gradient orbit for f(x)=|x|²/2 and g=0.
-- Every step is nonzero. The abstract slope is the true gradient norm.
example : let z : ℕ → ℝ := fun n => (1/2:ℝ)^n
    let f : ℝ → ℝ := fun x => ‖x‖^2/2
    (∀ n, 0 < ‖z (n+1)-z n‖) ∧
    (∀ n, z (n+1) ∈ prox[fun _ : ℝ => (0:EReal)]
      (z n-(1/2:ℝ) • gradient f (z n))) ∧
    (∀ n, f (z n) ≤ (1/2:ℝ)*(1/2:ℝ)^n) ∧
      ∃ p, Tendsto z atTop (𝓝 p) ∧
        ∀ n, dist (z n) p ≤ Real.sqrt (1/2:ℝ)*(Real.sqrt (1/2:ℝ))^n/
          (1-Real.sqrt (1/2:ℝ)) := by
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
  have hrate := tendsto_geometric_of_sqrt_kl_descent
    (z := z) (e := e) (slope := fun n => ENNReal.ofReal ‖gradient f (z n)‖)
    (μ := 1) (β := 1) (A := 2) (by norm_num) (by norm_num) (by norm_num)
    (fun n => by dsimp [e];positivity)
    (fun n => by rw [hd];dsimp [e];rw [hr];nlinarith [sq_nonneg (z n)])
    (fun n => by dsimp only;rw [hgrad,hd,hr,Real.norm_eq_abs,abs_of_pos (div_pos (hp n) (by norm_num)),one_mul]) hKL
  have hrr : (2:ℝ)^2*1^2/(4*1+2^2*1^2)=1/2 := by norm_num
  rw [hrr] at hrate
  have he0 : e 0=(1/2:ℝ) := by norm_num [e,z]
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
  refine ⟨hmove,hprox,?_,?_⟩
  · have hh := hrate.2.2.1
    rw [he0] at hh
    simpa only [e,f,Real.norm_eq_abs,sq_abs] using hh
  · simpa only [he0,div_one] using hrate.2.2.2
end OptlibRecovery.KLSqrtRate
