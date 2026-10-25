import ReasLib.Optimization.Algorithms.GradientDescent.GradientDescent
import experiment.«optlib-merge».tests.GDDataRecovery

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.GD
section Sequence
variable {E : Type*} {xm : E} {f : E → ℝ} {g : ℕ → E}

-- OPTLIB-0293
lemma mono_sum_prop_primal (mono : ∀ k : ℕ, f (g (k + 1)) ≤ f (g k)):
    ∀ n : ℕ , (Finset.range (n + 1)).sum (fun k ↦ f (g (k + 1))) ≥
      (n + (1 : ℝ)) * f (g (n + 2)) := by
  intro n
  have hu : Antitone (fun k ↦ f (g k)) := antitone_nat_of_succ_le mono
  have h := Finset.card_nsmul_le_sum (Finset.range (n + 1))
    (fun k ↦ f (g (k + 1))) (f (g (n + 2)))
    (fun i hi ↦ hu (by have h := Finset.mem_range.mp hi; omega))
  simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h

-- OPTLIB-0294
lemma mono_sum_prop_primal' (mono : ∀ k : ℕ, f (g (k + 1)) ≤ f (g k)):
    ∀ n : ℕ, (Finset.range (n.succ + 1)).sum (fun (k : ℕ) ↦ f (g (k + 1))) / (n.succ + 1)
      ≥ f (g (n + 2)) := by
  intro n
  have hu : Antitone (fun k ↦ f (g k)) := antitone_nat_of_succ_le mono
  have h := Finset.card_nsmul_le_sum (Finset.range (n.succ + 1))
    (fun k ↦ f (g (k + 1))) (f (g (n + 2)))
    (fun i hi ↦ hu (by have h := Finset.mem_range.mp hi; omega))
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (n.succ : ℝ) + 1)).mpr
  simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using h

-- OPTLIB-0295
lemma mono_sum_prop (mono : ∀ k: ℕ, f (g (k + 1)) ≤ f (g k)):
    ∀ n : ℕ ,  (f (g (n + 1)) -  f xm) ≤ (Finset.range (n + 1)).sum
    (fun (k : ℕ) ↦ f (g (k + 1)) - f xm) / (n + 1) := by
  intro n
  have hu : Antitone (fun k ↦ f (g k)) := antitone_nat_of_succ_le mono
  have h := Finset.card_nsmul_le_sum (Finset.range (n + 1))
    (fun k ↦ f (g (k + 1)) - f xm) (f (g (n + 1)) - f xm)
    (fun i hi ↦ sub_le_sub_right (hu (by have h := Finset.mem_range.mp hi; omega)) (f xm))
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  simpa only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm] using h

end Sequence
section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {f' : E → E} {l : NNReal} {xm x₀ : E} {a : ℝ}
variable {alg : Gradient_Descent_fix_stepsize f f' x₀}

-- OPTLIB-0299
lemma convex_function (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁)
    (hfun: ConvexOn ℝ Set.univ f) :
  ∀ x y, f x ≤ f y + inner ℝ (f' x) (x - y) := by
  intro x y
  have h := hfun.firstOrder_of_hasFDerivAt (h₁ x).hasFDerivAt (mem_univ x) (mem_univ y)
  simp only [toDual_apply_apply] at h
  have he : inner ℝ (f' x) (y - x) = -inner ℝ (f' x) (x - y) := by
    rw [← neg_sub x y, inner_neg_right]
  linarith

-- OPTLIB-0300
lemma convex_lipschitz (h₁ : ∀ x₁ : E, HasGradientAt f (f' x₁) x₁)
    (h₂ : l > (0 : ℝ)) (ha₁ : l ≤ 1 / a) (ha₂ : a > 0) (h₃ : LipschitzWith l f') :
    ∀ x : E, f (x - a • (f' x)) ≤ f x - a / 2 * ‖f' x‖ ^ 2 := by
  have hsmooth := smooth_of_field h₁ h₃
  have hstep : (l : ℝ) * a ≤ 1 := (le_div_iff₀ ha₂).mp ha₁
  intro x
  have h := hsmooth.gradient_step_upper_bound a x
  rw [gradient_eq h₁] at h
  have he : a / 2 ≤ a * (1 - (l : ℝ) * a / 2) := by
    nlinarith [mul_nonneg ha₂.le (sub_nonneg.mpr hstep)]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖f' x‖)]

-- OPTLIB-0301
lemma point_descent_for_convex (hfun : ConvexOn ℝ Set.univ f) (step₂ : alg.a ≤ 1 / alg.l) :
    ∀ k : ℕ, f (alg.x (k + 1)) ≤ f xm + 1 / ((2 : ℝ) * alg.a)
      * (‖alg.x k - xm‖ ^ 2 - ‖alg.x (k + 1) - xm‖ ^ 2) := by
  have hsmooth := smooth_of_field alg.diff alg.smooth
  have hstep : (alg.l : ℝ) * alg.a ≤ 1 := by
    nlinarith [(le_div_iff₀ alg.hl).mp step₂]
  intro k
  have h := hsmooth.gradient_step_potential hfun alg.step₁.le hstep (alg.x k) xm
  rw [gradient_eq alg.diff, ← alg.update k] at h
  have hpos : 0 < 2 * alg.a := by nlinarith [alg.step₁]
  have hr : f (alg.x (k + 1)) - f xm ≤
      (‖alg.x k - xm‖ ^ 2 - ‖alg.x (k + 1) - xm‖ ^ 2) / (2 * alg.a) :=
    (le_div_iff₀ hpos).mpr (by nlinarith [h])
  have he : (‖alg.x k - xm‖ ^ 2 - ‖alg.x (k + 1) - xm‖ ^ 2) / (2 * alg.a) =
      1 / (2 * alg.a) * (‖alg.x k - xm‖ ^ 2 - ‖alg.x (k + 1) - xm‖ ^ 2) := by ring
  rw [he] at hr
  linarith

-- OPTLIB-0302
lemma gradient_method (hfun: ConvexOn ℝ Set.univ f) (step₂ : alg.a ≤ 1 / alg.l) :
    ∀ k : ℕ, f (alg.x (k + 1)) - f xm ≤ 1 / (2 * (k + 1) * alg.a) * ‖x₀ - xm‖ ^ 2 := by
  have hsmooth := smooth_of_field alg.diff alg.smooth
  have hstep : (alg.l : ℝ) * alg.a ≤ 1 := by
    nlinarith [(le_div_iff₀ alg.hl).mp step₂]
  have hu : ∀ k : ℕ, alg.x (k + 1) = alg.x k - alg.a • gradient f (alg.x k) := by
    simpa only [gradient_eq alg.diff] using alg.update
  intro k
  simpa only [alg.initial] using
    hsmooth.gradient_descent_rate hfun alg.step₁ hstep hu k xm

end Hilbert
end OptlibRecovery.GD
