/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# Newton systems for a quadratic plus a squared positive form
-/

@[expose] public section

noncomputable section

namespace QuarticNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
         {A : E →L[ℝ] E} {σ : ℝ}


def quadratic (A : E →L[ℝ] E) (x : E) := inner ℝ x (A x)

def value (A : E →L[ℝ] E) (σ : ℝ) (x : E) : ℝ :=
  1/2 * ‖x‖^2 + σ/4 * quadratic A x ^ 2

def grad (A : E →L[ℝ] E) (σ : ℝ) (x : E) : E :=
  x + (σ * quadratic A x) • A x

def hess (A : E →L[ℝ] E) (σ : ℝ) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (σ * quadratic A x) • A +
    (2*σ) • (innerSL ℝ (A x)).smulRight (A x)

theorem hess_apply (x v : E) :
    hess A σ x v = v + (σ * quadratic A x) • A v +
      (2*σ * inner ℝ (A x) v) • A x := by
  simp [hess,mul_smul]

theorem quadratic_deriv (h : A.IsPositive) (x : E) :
    HasFDerivAt (quadratic A) ((2:ℝ) • innerSL ℝ (A x)) x := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (A.hasFDerivAt (x := x))
  convert! he using 1
  ext v
  have hh : inner ℝ (A x) v = inner ℝ x (A v) := h.isSymmetric x v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,smul_apply,smul_eq_mul,
    innerSL_apply_apply,id_eq,fderivInnerCLM_apply]
  rw [← hh, real_inner_comm (A x) v,two_mul]

theorem value_deriv [CompleteSpace E] (h : A.IsPositive) (σ : ℝ) (x : E) :
    HasGradientAt (value A σ) (grad A σ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have he := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul (1/2:ℝ)).add
    (((quadratic_deriv h x).pow 2).const_mul (σ/4))
  convert! he using 1
  ext v
  simp [grad]
  ring

theorem grad_deriv (h : A.IsPositive) (σ : ℝ) (x : E) :
    HasFDerivAt (grad A σ) (hess A σ x) x := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) x).add
    (((quadratic_deriv h x).const_mul σ).smul (A.hasFDerivAt (x := x)))
  convert! he using 1
  ext v
  simp [hess]
  module

theorem hess_deriv [CompleteSpace E] (h : A.IsPositive) (σ : ℝ) (x : E) :
    fderiv ℝ (gradient (value A σ)) x = hess A σ x := by
  rw [show gradient (value A σ) = grad A σ from funext fun v => (value_deriv h σ v).gradient]
  exact (grad_deriv h σ x).fderiv

theorem positive (h : A.IsPositive) (x : E) : 0 ≤ quadratic A x := h.inner_nonneg_right x

theorem coercive (h : A.IsPositive) (hσ : 0 ≤ σ) (x v : E) :
    ‖v‖^2 ≤ inner ℝ v (hess A σ x v) := by
  rw [hess_apply,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm (A x) v]
  have hq := mul_nonneg (mul_nonneg hσ (positive h x)) (h.inner_nonneg_right v)
  linarith only [hq,mul_nonneg hσ (sq_nonneg (inner ℝ (A x) v))]

theorem norm_hess (h : A.IsPositive) (hσ : 0 ≤ σ) (x v : E) :
    ‖v‖ ≤ ‖hess A σ x v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [← sq]
  exact (coercive h hσ x v).trans (real_inner_le_norm _ _)

/-- Equation on the next point itself, avoiding any convention about step signs. -/
def Full (A : E →L[ℝ] E) (σ : ℝ) (x z : E) : Prop :=
  hess A σ x (z-x) = -grad A σ x

theorem full_iff {x z : E} :
    Full A σ x z ↔ hess A σ x z = (2*σ*quadratic A x) • A x := by
  rw [Full,map_sub,sub_eq_iff_eq_add,hess_apply x x,grad,real_inner_comm x (A x)]
  rw [neg_add_cancel_left]
  rfl

theorem exists_unique [FiniteDimensional ℝ E] (h : A.IsPositive) (hσ : 0 ≤ σ) (x : E) :
    ∃! z, Full A σ x z := by
  let H := hess A σ x
  have hi : Function.Injective H.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    change hess A σ x v = 0 at hv
    have hl := norm_hess h hσ x v
    rw [hv,norm_zero] at hl
    exact norm_le_zero_iff.mp hl
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hi ((2*σ*quadratic A x) • A x)
  exact ⟨z,full_iff.mpr hz,fun _ hu => hi ((full_iff.mp hu).trans hz.symm)⟩

end QuarticNewton
