module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Optimization.Algorithms.GradientDescent.Descent
public import ReasLib.Optimization.Algorithms.GradientDescent.Iteration
import all ReasLib.Optimization.Algorithms.GradientDescent.Descent

@[expose] public section
noncomputable section
section
open Set InnerProductSpace
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : NNReal}

theorem is_l_smooth_on.gradient_descent_rate (hf : is_l_smooth_on f univ L)
    (hc : ConvexOn ℝ univ f) {x : ℕ → E} {a : ℝ} (ha : 0 < a)
    (hstep : (L : ℝ) * a ≤ 1)
    (hupdate : ∀ k : ℕ, x (k + 1) = x k - a • gradient f (x k)) (k : ℕ) (z : E) :
    f (x (k + 1)) - f z ≤ 1 / (2 * ((k : ℝ) + 1) * a) * ‖x 0 - z‖ ^ 2 := by
  let u := fun i : ℕ ↦ f (x (i + 1)) - f z
  let V := fun i : ℕ ↦ ‖x i - z‖ ^ 2
  have hmono : Antitone (fun i ↦ f (x i)) := antitone_nat_of_succ_le (fun i ↦ by
    rw [hupdate i]
    have hd := gradient_step_le_half hf ha.le hstep (x i)
    nlinarith [mul_nonneg (show 0 ≤ a / 2 by positivity) (sq_nonneg ‖gradient f (x i)‖)])
  have hu : Antitone u := by
    intro i j hij
    exact sub_le_sub_right (hmono (Nat.add_le_add_right hij 1)) (f z)
  have hp (i : ℕ) : 2 * a * u i ≤ V i - V (i + 1) := by
    dsimp [u, V]
    rw [hupdate i]
    exact hf.gradient_step_potential hc ha.le hstep (x i) z
  have h := hu.le_div_mul_succ_of_mul_le_sub (show 0 < 2 * a by positivity) k
    (fun i _ => hp i) (sq_nonneg ‖x (k + 1) - z‖)
  have hden : 2 * a * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * a := by ring
  rw [hden] at h
  simpa only [u, V, div_eq_mul_inv, one_div, one_mul, mul_comm] using h

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

theorem is_l_smooth_on.gradient_method_rate
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => a) x0 k)-f z ≤ ‖x0-z‖^2/(2*a*(k : ℝ)) := by
  cases k with
  | zero => omega
  | succ n =>
    have hr := hf.gradient_descent_rate hc ha hstep
      (gradient_method_succ f (fun _ => a) x0) n z
    rw [gradient_method_zero] at hr
    exact hr.trans_eq (by
      simp only [Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring)

/- The standard GD step `1/L` gives the explicit coefficient `L/(2k)`. -/

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

theorem is_l_smooth_on.gradient_method_inverse_smoothness_rate
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hL : 0 < L)
    (x0 z : E) {k : ℕ} (hk : 1 ≤ k) :
    f (gradient_method f (fun _ => 1/(L : ℝ)) x0 k)-f z ≤
      (L : ℝ)*‖x0-z‖^2/(2*(k : ℝ)) := by
  have hLr : (0 : ℝ) < L := hL
  have hr := hf.gradient_method_rate hc (one_div_pos.mpr hLr)
    (by simp [div_eq_mul_inv, ne_of_gt hLr]) x0 z hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact hr.trans_eq (by field_simp [ne_of_gt hLr, hk0])

/- A concrete iteration budget guarantees the requested objective accuracy for
the recursive GD method. For positive epsilon, the budget is equivalently
`k ≥ ‖x0-z‖²/(2*a*epsilon)`; the theorem also includes the nonnegative gap. -/

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {L : NNReal}
variable [FiniteDimensional ℝ E]

theorem is_l_smooth_on.gradient_method_gap_le_of_iteration_budget
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f)
    {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1) (x0 : E)
    {z : E} (hz : IsMinOn f univ z) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hbudget : ‖x0-z‖^2 ≤ 2*a*(k : ℝ)*ε) :
    0 ≤ f (gradient_method f (fun _ => a) x0 k)-f z ∧
      f (gradient_method f (fun _ => a) x0 k)-f z ≤ ε := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine ⟨sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
  apply (hf.gradient_method_rate hc ha hstep x0 z hk).trans
  apply (div_le_iff₀ (show 0 < 2*a*(k : ℝ) by positivity)).mpr
  simpa only [mul_comm] using hbudget

/- The recursive strongly convex GD method has explicit geometric distance and
objective bounds, including a verified contraction factor. -/

end
