/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Residual stability of the convex cubic Newton equation
-/

@[expose] public section

noncomputable section

namespace CubicComparison

open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The monotone part of the first-order equation for a cubic model.
The coefficient of the cubic in the objective is ρ / 3. -/
def force (H : E →L[ℝ] E) (ρ : ℝ) (x : E) : E :=
  H x + (ρ*‖x‖) • x

theorem radial_monotone (x y : E) :
    ‖x-y‖^3 ≤ 2*⟪‖x‖ • x-‖y‖ • y,x-y⟫ := by
  have ht := mul_le_mul_of_nonneg_right (norm_sub_le x y) (sq_nonneg ‖x-y‖)
  rw [norm_sub_sq_real] at ht
  have he : 0 ≤ (‖x‖-‖y‖)^2*(‖x‖+‖y‖) := by positivity
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm x y]
  rw [pow_succ,norm_sub_sq_real]
  linarith only [ht,he]

variable {H : E →L[ℝ] E} {ρ : ℝ}

theorem force_monotone (hp : ∀ u, 0 ≤ ⟪H u,u⟫) (hr : 0 ≤ ρ) (x y : E) :
    ρ*‖x-y‖^3 ≤ 2*⟪force H ρ x-force H ρ y,x-y⟫ := by
  have hi := hp (x-y)
  rw [map_sub] at hi
  have he : force H ρ x-force H ρ y = H x-H y+ρ • (‖x‖ • x-‖y‖ • y) := by
    rw [force,force,smul_sub,smul_smul,smul_smul]
    abel
  rw [he,inner_add_left,real_inner_smul_left]
  linarith only [hi,mul_le_mul_of_nonneg_left (radial_monotone x y) hr]

/-- A residual controls the squared distance to an exact solution.
No lower bound on the spectrum of H is required. -/
theorem force_error (hp : ∀ u, 0 ≤ ⟪H u,u⟫) (hr : 0 ≤ ρ) (x y : E) :
    ρ*‖x-y‖^2 ≤ 2*‖force H ρ x-force H ρ y‖ := by
  by_cases h : x=y
  · simp [h]
  apply (mul_le_mul_iff_left₀ (norm_sub_pos_iff.mpr h)).mp
  linarith only [force_monotone hp hr x y,
    (le_abs_self _).trans (abs_real_inner_le_norm (force H ρ x-force H ρ y) (x-y))]

theorem force_injective (hp : ∀ u, 0 ≤ ⟪H u,u⟫) (hr : 0 < ρ) :
    Function.Injective (force H ρ) := by
  intro x y h
  have hi := force_error hp hr.le x y
  rw [h,sub_self,norm_zero,mul_zero] at hi
  by_contra! hn
  exact (mul_pos hr (sq_pos_of_pos (norm_sub_pos_iff.mpr hn))).not_ge hi

/-- Stability under simultaneous changes in the linear and quadratic
terms. It is enough to control the changing operator at the limit point. -/
theorem tendsto_of_residual {ι : Type*} {l : Filter ι}
    {A : ι → E →L[ℝ] E} {x : ι → E} {y : E}
    (hp : ∀ᶠ i in l, ∀ u, 0 ≤ ⟪A i u,u⟫) (hr : 0 < ρ)
    (he : Tendsto (fun i => force (A i) ρ (x i)-force (A i) ρ y) l (𝓝 0)) :
    Tendsto x l (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := ((he.norm.const_mul 2).div_const ρ).sqrt
  simp only [norm_zero,mul_zero,zero_div,Real.sqrt_zero] at hu
  refine squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) ?_ hu
  filter_upwards [hp] with i hi
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  exact force_error hi hr.le _ _

/-- Inverse of the unscaled gradient of x ↦ ‖x‖³ / 3. -/
def inverseRadial (x : E) : E := (Real.sqrt ‖x‖)⁻¹ • x

theorem norm_inverseRadial (x : E) : ‖inverseRadial x‖ = Real.sqrt ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx,inverseRadial]
  have hp := Real.sqrt_pos.mpr (norm_pos_iff.mpr hx)
  rw [inverseRadial,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm,← div_eq_mul_inv,div_eq_iff hp.ne']
  rw [← sq,Real.sq_sqrt (norm_nonneg x)]

@[simp] theorem radial_inverseRadial (x : E) :
    ‖inverseRadial x‖ • inverseRadial x = x := by
  by_cases h : x=0
  · simp [h,inverseRadial]
  rw [norm_inverseRadial,inverseRadial,
    smul_inv_smul₀ (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne']

@[simp] theorem inverseRadial_radial (x : E) :
    inverseRadial (‖x‖ • x) = x := by
  by_cases h : x=0
  · simp [h,inverseRadial]
  rw [inverseRadial,norm_smul,Real.norm_of_nonneg (norm_nonneg x),
    ← sq,Real.sqrt_sq (norm_nonneg x),inv_smul_smul₀ (norm_ne_zero_iff.mpr h)]

theorem inverseRadial_error (x y : E) :
    ‖inverseRadial x-inverseRadial y‖^2 ≤ 2*‖x-y‖ := by
  simpa [force] using force_error (H:=(0:E →L[ℝ] E))
    (fun u => by simp) (ρ:=1) zero_le_one (inverseRadial x) (inverseRadial y)

@[fun_prop] theorem continuous_inverseRadial :
    Continuous (inverseRadial (E:=E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let A : E → E →L[ℝ] E := fun _ => 0
  apply tendsto_of_residual (ρ:=1) (A:=A)
    (Eventually.of_forall (fun _ _ => by simp [A])) zero_lt_one
  simpa [force,A] using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x:=x))

end CubicComparison
