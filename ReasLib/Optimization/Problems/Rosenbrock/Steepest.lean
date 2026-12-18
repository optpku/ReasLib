/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.Rosenbrock.Derivatives
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Steepest descent on the Rosenbrock valley

On the standard starting sublevel, a comparison step of size 10⁻⁵
contracts the value. An exact nonnegative line search is attained and
does at least as well. The argument also permits any improving search
that retains this comparison step.
-/

@[expose] public section

noncomputable section

namespace Rosenbrock

open Filter Topology

local notation "P" => rosenbrockPoint


namespace Steepest

def trial (x : P) (a : ℝ) := x - a • gradient rosenbrockFunction x
def speed (x : P) := grad₀ x^2 + grad₁ x^2

def Level (x : P) := rosenbrockFunction x ≤ 24.2

theorem initial : Level rosenbrockInitialPoint := by
  norm_num [Level,rosenbrockFunction,rosenbrockInitialPoint]

theorem bounds {x : P} (h : Level x) : |x 0| ≤ 6 ∧ |residual x| ≤ 0.5 := by
  unfold Level at h
  rw [value] at h
  constructor
  · have ht : |1-x 0| ≤ 5 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
      linarith only [h,sq_nonneg (residual x)]
    rw [abs_le] at *
    constructor <;> linarith
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
  linarith only [h,sq_nonneg (1-x 0)]

theorem norm_bound {x : P} (h : Level x) : ‖x‖ ≤ 40 := by
  obtain ⟨ha,hb⟩ := bounds h
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs] at ha
  have hy : |x 1| ≤ 37 := by
    rw [abs_le] at hb ⊢
    unfold residual at hb
    constructor <;> linarith [sq_nonneg (x 0)]
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs] at hy
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linarith

theorem pl {x : P} (h : Level x) : rosenbrockFunction x ≤ 73*speed x := by
  have ha := (bounds h).1
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs] at ha
  have he : 1-x 0 = -(grad₀ x + 2*x 0*grad₁ x)/2 := by unfold grad₀ grad₁; ring
  have hr : 100*residual x ^ 2 = grad₁ x^2/400 := by unfold grad₁; ring
  rw [value,he,hr,speed]
  linarith only [sq_nonneg (grad₀ x-2*x 0*grad₁ x),sq_nonneg (grad₀ x),
    sq_nonneg (grad₁ x),mul_le_mul_of_nonneg_right ha (sq_nonneg (grad₁ x))]

theorem exact_expansion (x : P) (a : ℝ) :
    rosenbrockFunction (trial x a) = rosenbrockFunction x - a*speed x +
      a^2*((1+200*residual x)*grad₀ x^2 +
        100*((2*x 0-a*grad₀ x)*grad₀ x - grad₁ x)^2) := by
  have ht : residual (trial x a) = residual x -
      a*((2*x 0-a*grad₀ x)*grad₀ x - grad₁ x) := by
    simp [trial,gradient_eq,vector,residual]
    ring
  have hx : trial x a 0 = x 0 - a*grad₀ x := by simp [trial,gradient_eq,vector]
  rw [value,ht,hx,value,speed]
  have h₀ : 2*(1-x 0) = -grad₀ x + 400*x 0*residual x := by unfold grad₀; ring
  have h₁ : 200*residual x = -grad₁ x := by unfold grad₁; ring
  linear_combination a * grad₀ x * h₀ + a * grad₁ x * h₁

theorem motion_bound {x : P} (h : Level x) :
    |2*x 0 - 0.00001*grad₀ x| ≤ 13 := by
  obtain ⟨ha,hb⟩ := bounds h
  have hp := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hp
  rw [abs_le] at ha ⊢
  unfold grad₀
  constructor <;> linarith

theorem compare {x : P} (h : Level x) :
    rosenbrockFunction (trial x 0.00001) ≤ (14599999/14600000)*rosenbrockFunction x := by
  have hd := motion_bound h
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs] at hd
  have hr := (abs_le.mp (bounds h).2).2
  have hu : rosenbrockFunction (trial x 0.00001) ≤ rosenbrockFunction x - 0.000005 * speed x := by
    rw [exact_expansion,speed]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (grad₀ x)),
      mul_le_mul_of_nonneg_right hr (sq_nonneg (grad₀ x)),sq_nonneg (grad₀ x),sq_nonneg (grad₁ x),
      sq_nonneg ((2*x 0-0.00001*grad₀ x)*grad₀ x+grad₁ x)]
  linarith only [hu,pl h]

def Exact (x : P) (a : ℝ) : Prop :=
  0 ≤ a ∧ IsMinOn (fun t => rosenbrockFunction (trial x t)) (Set.Ici 0) a

theorem exact_exists {x : P} (h : Level x) : ∃ a, Exact x a := by
  let g := gradient rosenbrockFunction x
  by_cases hg : g = 0
  · refine ⟨0,le_rfl,?_⟩
    intro t _
    change rosenbrockFunction (x - (0:ℝ) • g) ≤ rosenbrockFunction (x - t • g)
    simp [hg]
  let R := 80/‖g‖
  have hn := norm_pos_iff.mpr hg
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let f := fun a => rosenbrockFunction (trial x a)
  have hc : Continuous f := by unfold f trial rosenbrockFunction; fun_prop
  have hm : 0 ∈ Set.Icc 0 R := ⟨le_rfl,hR⟩
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_isMinOn ⟨0,hm⟩ hc.continuousOn
  refine ⟨t,ht.1,?_⟩
  intro s hs
  change 0 ≤ s at hs
  rcases le_or_gt s R with h'|h'
  · exact he ⟨hs,h'⟩
  change f t ≤ f s
  refine le_trans (b := f 0) (he hm) ?_
  by_contra! hf
  have hu : Level (x - s • g) := by
    have heq : f 0 = rosenbrockFunction x := by simp [f,trial]
    exact hf.le.trans (heq.le.trans h)
  have hl := (div_lt_iff₀ hn).mp h'
  have hw := norm_sub_le x (x-s • g)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at hw
  linarith only [hl,hw,norm_bound h,norm_bound hu]

theorem rate {v : ℕ → P} (h : Level (v 0))
    (hv : ∀ k, rosenbrockFunction (v (k+1)) ≤ rosenbrockFunction (trial (v k) 0.00001)) :
    (∀ k, rosenbrockFunction (v k) ≤ (14599999/14600000)^k * rosenbrockFunction (v 0)) ∧
    Tendsto v atTop (𝓝 rosenbrockMinimizer) := by
  have hl (k : ℕ) : Level (v k) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      refine (hv _).trans ((compare ih).trans ?_)
      unfold Level at ih
      linarith
  have he (k : ℕ) : rosenbrockFunction (v k) ≤ (14599999/14600000)^k * rosenbrockFunction (v 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (hv _).trans ((compare (hl _)).trans (mul_le_mul_of_nonneg_left ih (by norm_num)))
  refine ⟨he,tendsto_of_value ?_⟩
  apply squeeze_zero (fun k => rosenbrockFunction_nonneg _) he
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 14599999/14600000) (by norm_num)).mul_const (rosenbrockFunction (v 0))

end Steepest

end Rosenbrock
