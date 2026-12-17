/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith

/-! # Squared violations of mixed equality and inequality constraints -/

public section

noncomputable section

open Filter Set Topology

namespace SmoothFritzJohn

/-- The square of the negative part is differentiable also at the join. -/
theorem hasDerivAt_min_zero_sq (z : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0) ^ 2) (2 * min z 0) z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [min_eq_left h.le]
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    rw [min_eq_left (le_of_lt hy)]
  · simp only [min_self, mul_zero]
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hl : HasDerivWithinAt (fun y : ℝ => min y 0 ^ 2) 0 (Iic 0) 0 :=
      hd.hasDerivWithinAt.congr (fun y hy => by rw [min_eq_left hy]) (by simp)
    have hr : HasDerivWithinAt (fun y : ℝ => min y 0 ^ 2) 0 (Ici 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by rw [min_eq_right hy]; simp) (by simp)
    exact (hl.union hr).hasDerivAt (by simp)
  · rw [min_eq_right h.le, mul_zero]
    apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [min_eq_right (le_of_lt hy)]
    simp

variable {ι E : Type*}

open scoped Classical in
/-- Signed violation, with inequalities written as nonnegative constraints. -/
@[expose] def residual (I : Set ι) (i : ι) (z : ℝ) : ℝ :=
  if i ∈ I then min z 0 else z

theorem residual_eq_zero_iff (I : Set ι) (i : ι) (z : ℝ) :
    residual I i z = 0 ↔ (i ∈ I → 0 ≤ z) ∧ (i ∉ I → z = 0) := by
  by_cases h : i ∈ I <;> simp [residual, h]

theorem hasDerivAt_residual_sq (I : Set ι) (i : ι) (z : ℝ) :
    HasDerivAt (fun y => residual I i y ^ 2) (2 * residual I i z) z := by
  by_cases h : i ∈ I
  · simpa [residual, h] using hasDerivAt_min_zero_sq z
  · simpa [residual, h] using hasDerivAt_pow 2 z

variable [Fintype ι] (I : Set ι) (c : ι → E → ℝ)

/-- The feasible set is the zero set of this nonnegative function. -/
def penalty (x : E) := ∑ i, residual I i (c i x) ^ 2

theorem penalty_nonneg (x : E) : 0 ≤ penalty I c x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem penalty_eq_zero_iff (x : E) :
    penalty I c x = 0 ↔ ∀ i, (i ∈ I → 0 ≤ c i x) ∧ (i ∉ I → c i x = 0) := by
  simp [penalty, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (residual I i (c i x))),
    residual_eq_zero_iff]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem hasFDerivAt_penalty (hc : ∀ i, DifferentiableAt ℝ (c i) x) :
    HasFDerivAt (penalty I c)
      (∑ i, (2 * residual I i (c i x)) • fderiv ℝ (c i) x) x :=
  HasFDerivAt.fun_sum (A := fun i y => residual I i (c i y) ^ 2)
    fun i _ => (hasDerivAt_residual_sq I i (c i x)).comp_hasFDerivAt x
      (hc i).hasFDerivAt

/-- The penalty derivative has the opposite sign of the multiplier for each inequality. -/
theorem penalty_stationarity {g : E → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g x) (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hm : IsLocalMin (fun y => t * g y + penalty I c y) x) :
    t • fderiv ℝ g x =
      ∑ i, (-(2 * residual I i (c i x))) • fderiv ℝ (c i) x := by
  have hd := (hg.hasFDerivAt.const_mul t).add (hasFDerivAt_penalty I c hc)
  simp only [neg_smul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left (hd.fderiv.symm.trans hm.fderiv_eq_zero)

end SmoothFritzJohn
end
