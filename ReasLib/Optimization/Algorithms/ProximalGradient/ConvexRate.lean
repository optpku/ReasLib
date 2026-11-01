module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.MergeRecovery.PrivateAccess
public import ReasLib.Optimization.Proximal.RealValued.Optimality
public import ReasLib.Optimization.Algorithms.ProximalGradient.Descent

@[expose] public section
noncomputable section

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {L : NNReal}

theorem is_l_smooth_on.proximal_gradient_rate (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0<a)
    (hstep:(L:ℝ)*a ≤ 1) {x:ℕ→E}
    (hupdate:∀k,x (k+1) ∈ prox[(a • h).toEReal] (x k-a • gradient f (x k)))
    (k:ℕ) (z:E) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z)  ≤  1/(2*((k:ℝ)+1)*a)*‖x 0-z‖^2 := by
  let u := fun i:ℕ => (f (x (i+1))+h (x (i+1)))-(f z+h z)
  let V := fun i:ℕ => ‖x i-z‖^2
  have hmono : Antitone (fun i=>f (x i)+h (x i)) := antitone_nat_of_succ_le (fun i=>by
    have hp := hf.proximal_gradient_step_potential hfc hhc ha.le (hupdate i) (x i)
    simp only [sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_sub] at hp
    have hr := mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg ‖x (i+1)-x i‖)
    nlinarith [sq_nonneg ‖x (i+1)-x i‖])
  have hu : Antitone u := by
    intro i j hij
    exact sub_le_sub_right (hmono (Nat.add_le_add_right hij 1)) (f z+h z)
  have hp (i:ℕ) : 2*a*u i ≤ V i-V (i+1) := by
    have ht := hf.proximal_gradient_step_potential hfc hhc ha.le (hupdate i) z
    have hr := mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg ‖x (i+1)-x i‖)
    dsimp [u,V]
    linarith
  have h := hu.le_div_mul_succ_of_mul_le_sub (show 0 < 2 * a by positivity) k
    (fun i _ => hp i) (sq_nonneg ‖x (k + 1) - z‖)
  have hden : 2 * a * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * a := by ring
  rw [hden] at h
  simpa only [u, V, div_eq_mul_inv, one_div, one_mul, mul_comm] using h

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- Convex PG has a nonnegative objective gap bounded by the explicit `1/(2ak)`
constant at every positive iterate. No value or primal convergence is assumed. -/
theorem is_l_smooth_on.proximal_gradient_gap_bounds
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ ‖x 0-z‖^2/(2*a*(k : ℝ)) := by
  refine ⟨sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
  cases k with
  | zero => omega
  | succ n =>
    exact (hf.proximal_gradient_rate hc hh ha hstep hx n z).trans_eq (by
      simp only [Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring)

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- The standard PG step `1/L` has the explicit `L/(2k)` gap coefficient. -/
theorem is_l_smooth_on.proximal_gradient_inverse_smoothness_gap_bounds
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    (hL : 0 < L) {x : ℕ → E}
    (hx : ∀ n, x (n+1) ∈ prox[((1/(L : ℝ)) • h).toEReal]
      (x n-(1/(L : ℝ)) • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ (L : ℝ)*‖x 0-z‖^2/(2*(k : ℝ)) := by
  have hLr : (0 : ℝ) < L := hL
  have hr := hf.proximal_gradient_gap_bounds hc hh (one_div_pos.mpr hLr)
    (by simp [div_eq_mul_inv, ne_of_gt hLr]) hx hz hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact ⟨hr.1, hr.2.trans_eq (by field_simp [ne_of_gt hLr, hk0])⟩

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- A finite iteration budget gives an explicit convex-PG accuracy guarantee. -/
theorem is_l_smooth_on.proximal_gradient_gap_le_of_iteration_budget
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hbudget : ‖x 0-z‖^2 ≤ 2*a*(k : ℝ)*ε) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ ε := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr := hf.proximal_gradient_gap_bounds hc hh ha hstep hx hz hk
  refine ⟨hr.1, hr.2.trans ?_⟩
  apply (div_le_iff₀ (show 0 < 2*a*(k : ℝ) by positivity)).mpr
  simpa only [mul_comm] using hbudget

end
