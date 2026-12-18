/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.Quartic.Derivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# Global decrease and cubic local convergence for positive quartic objectives

All estimates apply to a full Newton step, to exact line search on the
Newton direction, and to any search retaining the better of its trial and
the full step.
-/

@[expose] public section

noncomputable section

namespace QuarticNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
         {A : E →L[ℝ] E} {σ : ℝ}


open Filter Topology

variable {x y z : E}

theorem norm_sq_le (A : E →L[ℝ] E) (hσ : 0 ≤ σ) (x : E) :
    ‖x‖^2 ≤ 2 * value A σ x := by
  unfold value
  linarith only [mul_nonneg hσ (sq_nonneg (quadratic A x))]

theorem value_nonneg (A : E →L[ℝ] E) (hσ : 0 ≤ σ) (x : E) : 0 ≤ value A σ x := by
  unfold value
  positivity

theorem Full.identity (hz : Full A σ x z) :
    ‖z‖^2 + σ*quadratic A x*quadratic A z + 2*σ*(inner ℝ (A x) z)^2 =
      2*σ*quadratic A x*inner ℝ (A x) z := by
  have he := congrArg (fun u => inner ℝ z u) (full_iff.mp hz)
  rw [hess_apply,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm (A x) z] at he
  unfold quadratic at *
  linarith only [he]

theorem Full.quadratic_le (hz : Full A σ x z) (h : A.IsPositive) (hσ : 0 ≤ σ) :
    quadratic A z ≤ quadratic A x / 2 := by
  have hp := positive h x
  by_cases hq : 0 < σ * quadratic A x
  · apply le_of_mul_le_mul_left _ hq
    linarith only [hz.identity,sq_nonneg ‖z‖,
      mul_nonneg hσ (sq_nonneg (2*inner ℝ (A x) z - quadratic A x))]
  have hh : σ * quadratic A x = 0 := le_antisymm (le_of_not_gt hq) (mul_nonneg hσ hp)
  have hv := norm_hess h hσ x z
  rw [full_iff.mp hz,mul_assoc,hh,mul_zero,zero_smul,norm_zero] at hv
  rw [norm_le_zero_iff.mp hv]
  simp only [quadratic, inner_zero_left]
  exact div_nonneg hp (by norm_num)

theorem Full.decrease (hz : Full A σ x z) (h : A.IsPositive) (hσ : 0 ≤ σ) :
    value A σ z ≤ (4/5)*value A σ x := by
  have ht := positive h (z - (0.4:ℝ) • x)
  have hs : inner ℝ x (A z) = inner ℝ (A x) z := (h.isSymmetric x z).symm
  rw [quadratic,map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    hs,real_inner_comm (A x) z] at ht
  have ha : 0 ≤ quadratic A z - 0.8*inner ℝ (A x) z + 0.16*quadratic A x := by
    unfold quadratic
    linarith only [ht]
  have hb : quadratic A z ≤ quadratic A x := (hz.quadratic_le h hσ).trans
    (half_le_self (positive h x))
  unfold value
  linarith only [hz.identity,sq_nonneg ‖x‖,
    mul_nonneg (mul_nonneg hσ (positive h x)) ha,
    mul_le_mul_of_nonneg_left hb (mul_nonneg hσ (positive h z)),
    mul_nonneg hσ (sq_nonneg (inner ℝ (A x) z - 0.4*quadratic A x))]

theorem Full.upper (hz : Full A σ x z) (h : A.IsPositive) (hσ : 0 ≤ σ) :
    2 * value A σ z ≤ ‖(2*σ*quadratic A x) • A x‖^2 := by
  have hl : 2 * value A σ z ≤ inner ℝ z (hess A σ x z) := by
    rw [hess_apply,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm (A x) z]
    have ha := mul_le_mul_of_nonneg_left (hz.quadratic_le h hσ)
      (mul_nonneg hσ (positive h z))
    unfold value quadratic at *
    linarith only [ha,mul_nonneg hσ (sq_nonneg (inner ℝ (A x) z)),
      mul_nonneg hσ (sq_nonneg (inner ℝ z (A z)))]
  rw [← full_iff.mp hz,sq]
  exact hl.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_hess h hσ x z) (norm_nonneg _)))

theorem cubic (hz : Full A σ x z) (h : A.IsPositive) (hσ : 0 ≤ σ)
    (hy : value A σ y ≤ value A σ z) :
    ‖y‖ ≤ 2 * σ * ‖A‖^2 * ‖x‖^3 := by
  have hp := positive h x
  have hl : ‖y‖ ≤ ‖(2*σ*quadratic A x) • A x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((norm_sq_le A hσ y).trans
        ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans (hz.upper h hσ)))
  have hq : quadratic A x ≤ ‖x‖ * (‖A‖ * ‖x‖) :=
    (real_inner_le_norm x (A x)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hl
  calc
    _ ≤ _ := hl
    _ ≤ 2*σ*(‖x‖*(‖A‖*‖x‖))*(‖A‖*‖x‖) := mul_le_mul
      (mul_le_mul_of_nonneg_left hq (by positivity)) (A.le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def Accepted (A : E →L[ℝ] E) (σ : ℝ) (x y : E) :=
  ∃ z, Full A σ x z ∧ value A σ y ≤ value A σ z

theorem Full.accepted (hz : Full A σ x z) : Accepted A σ x z := ⟨z,hz,le_rfl⟩

theorem Full.line (hz : Full A σ x z) {t : ℝ}
    (h : IsMinOn (fun a : ℝ => value A σ (x + a • (z-x))) (Set.Ici 0) t) :
    Accepted A σ x (x + t • (z-x)) := by
  refine ⟨z,hz,?_⟩
  simpa using h (show (1:ℝ) ∈ Set.Ici 0 by simp)

theorem rate (h : A.IsPositive) (hσ : 0 ≤ σ) {v : ℕ → E}
    (hv : ∀ k, Accepted A σ (v k) (v (k+1))) :
    (∀ k, value A σ (v k) ≤ (4/5)^k * value A σ (v 0)) ∧
    (∀ k, ‖v (k+1)‖ ≤ 2 * σ * ‖A‖^2 * ‖v k‖^3) ∧ Tendsto v atTop (𝓝 0) := by
  have hl (k : ℕ) : value A σ (v k) ≤ (4/5)^k * value A σ (v 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨z,hz,hy⟩ := hv k
      rw [pow_succ',mul_assoc]
      exact hy.trans ((hz.decrease h hσ).trans (mul_le_mul_of_nonneg_left ih (by norm_num)))
  refine ⟨hl,fun k => ?_,?_⟩
  · obtain ⟨z,hz,hy⟩ := hv k
    exact cubic hz h hσ hy
  · have hf : Tendsto (fun k => value A σ (v k)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => value_nonneg A hσ _) hl
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
        (by norm_num)).mul_const (value A σ (v 0))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => Real.le_sqrt_of_sq_le (norm_sq_le A hσ (v k)))
    simpa using (hf.const_mul 2).sqrt

end QuarticNewton
