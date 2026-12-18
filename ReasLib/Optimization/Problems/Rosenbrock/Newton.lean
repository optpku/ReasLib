/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.Rosenbrock.Derivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pure Newton dynamics for the Rosenbrock objective

The first step enters the region y ≤ x². On that region the horizontal
error contracts and the next residual is the square of the horizontal
step. This explains convergence even when an early full step increases
the objective.
-/

@[expose] public section

noncomputable section

namespace Rosenbrock

open Filter Topology

local notation "P" => rosenbrockPoint


namespace Newton

def motion (x : P) := (1-x 0)/(1 + 200*residual x)

def step (x : P) : P := !₂[x 0+motion x, x 0^2+2*x 0*motion x]

def iterate (x : P) : ℕ → P
  | 0 => x
  | k+1 => step (iterate x k)

def err (x : P) := |1-x 0|

theorem residual_step (x : P) : residual (step x) = motion x ^ 2 := by
  simp [residual,step]
  ring

theorem equation {x : P} (h : 1 + 200*residual x ≠ 0) :
    fderiv ℝ (gradient rosenbrockFunction) x (step x - x) = -gradient rosenbrockFunction x := by
  rw [hess_apply,gradient_eq]
  have hm : (1 + 200*residual x)*motion x = 1-x 0 := mul_div_cancel₀ _ h
  ext i
  fin_cases i <;> simp [vector,step,grad₀,grad₁] <;>
    unfold residual at hm ⊢ <;> linarith only [hm]

theorem unique {x z : P} (h : 1 + 200*residual x ≠ 0)
    (hz : fderiv ℝ (gradient rosenbrockFunction) x (z-x) = -gradient rosenbrockFunction x) :
    z = step x := by
  have he := hz.trans (equation h).symm
  rw [hess_apply,hess_apply] at he
  have h₀ := congrArg (fun u : P => u 0) he
  have h₁ := congrArg (fun u : P => u 1) he
  simp at h₀ h₁
  have ha : z 0 = step x 0 := by
    apply mul_left_cancel₀ h
    linarith only [h₀,congrArg (fun t : ℝ => x 0 * t) h₁]
  rw [ha] at h₁
  have hb : z 1 = step x 1 := by linarith
  ext i
  fin_cases i
  · exact ha
  · exact hb

theorem err_motion {x : P} (h : 0 ≤ residual x) :
    err (step x) = 200*residual x*|motion x| ∧
    err x = err (step x) + |motion x| := by
  have hn : 0 < 1 + 200*residual x := by positivity
  have hm : (1 + 200*residual x)*motion x = 1-x 0 := mul_div_cancel₀ _ hn.ne'
  have he : 1-step x 0 = 200*residual x*motion x := by
    simp only [step,WithLp.ofLp_toLp,Matrix.cons_val_zero]
    linarith only [hm]
  unfold err
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 200*residual x by positivity),← hm,
    abs_mul,abs_of_pos hn]
  constructor <;> ring

theorem residual_bound {x : P} (h : 0 ≤ residual x) :
    residual (step x) ≤ err x^2 := by
  rw [residual_step,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [(err_motion h).2]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem quadratic {x : P} (h : 0 ≤ residual x) :
    err (step x) + residual (step x) ≤ 201*(err x + residual x)^2 := by
  have he : |motion x| ≤ err x := by
    rw [(err_motion h).2]
    exact le_add_of_nonneg_left (abs_nonneg _)
  linarith only [(err_motion h).1,residual_bound h,
    mul_le_mul_of_nonneg_left he h,mul_nonneg h (show 0 ≤ err x from abs_nonneg _),
    sq_nonneg (err x),sq_nonneg (residual x)]

theorem converge_from_region {v : ℕ → P} (hv : ∀ k, v (k+1) = step (v k))
    (h₀ : 0 ≤ residual (v 0)) : Tendsto v atTop (𝓝 rosenbrockMinimizer) := by
  let B := max (residual (v 0)) (err (v 0)^2)
  let q := 200*B/(1+200*B)
  have hb : 0 ≤ B := h₀.trans (le_max_left _ _)
  have hp : 0 ≤ q := by dsimp [q]; positivity
  have hl : q < 1 := by
    dsimp [q]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hi (k) : 0 ≤ residual (v k) ∧ residual (v k) ≤ B ∧ err (v k) ≤ err (v 0) := by
    induction k with
    | zero => exact ⟨h₀,le_max_left _ _,le_rfl⟩
    | succ k ih =>
      rw [hv k]
      refine ⟨by rw [residual_step]; exact sq_nonneg _,(residual_bound ih.1).trans
        ((pow_le_pow_left₀ (abs_nonneg _) ih.2.2 2).trans (le_max_right _ _)),?_⟩
      exact le_trans ((le_add_of_nonneg_right (abs_nonneg _)).trans_eq (err_motion ih.1).2.symm)
        ih.2.2
  have hj (k) : err (v k) ≤ q^k*err (v 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hp)
      rw [hv k]
      unfold q
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      obtain ⟨he,hm⟩ := err_motion (hi k).1
      rw [hm]
      linarith only [he,mul_le_mul_of_nonneg_right (hi k).2.1 (abs_nonneg (motion (v k)))]
  have he : Tendsto (fun k => err (v k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) hj
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp hl).mul_const (err (v 0))
  have hr : Tendsto (fun k => residual (v k)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply squeeze_zero (fun k => (hi (k+1)).1) (g := fun k => err (v k)^2)
    · intro k
      rw [hv k]
      exact residual_bound (hi k).1
    simpa using he.pow 2
  apply tendsto_of_value
  simpa [value,err,sq_abs] using ((hr.pow 2).const_mul 100).add (he.pow 2)

/-- Once the initial Hessian is nonsingular, every update is the unique Newton
solution. This also covers starts above the parabola where it is indefinite. -/
theorem run {x : P} (h : 1 + 200*residual x ≠ 0) :
    (∀ k z, fderiv ℝ (gradient rosenbrockFunction) (iterate x k) (z-iterate x k) =
      -gradient rosenbrockFunction (iterate x k) ↔ z = iterate x (k+1)) ∧
    Tendsto (iterate x) atTop (𝓝 rosenbrockMinimizer) := by
  constructor
  · intro k z
    have hn : 1 + 200*residual (iterate x k) ≠ 0 := by
      cases k with
      | zero => exact h
      | succ k =>
        rw [iterate,residual_step]
        positivity
    exact ⟨unique hn,fun hz => hz ▸ equation hn⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply converge_from_region (fun k => rfl)
  exact (residual_step x).symm ▸ sq_nonneg (motion x)

end Newton

end Rosenbrock
