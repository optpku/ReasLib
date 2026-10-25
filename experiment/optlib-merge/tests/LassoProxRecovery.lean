import ReasLib.Optimization.Proximal.Separable
import ReasLib.Optimization.Proximal.Scalar.Linear
import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue
import ReasLib.Optimization.Proximal.Scalar.Cubic
import ReasLib.Optimization.Proximal.Scalar.LogBarrier
import ReasLib.Optimization.Proximal.Indicator
import Mathlib.Data.Real.Sign
import experiment.«optlib-merge».tests.ProxViewsDataRecovery

noncomputable section
open Set
namespace OptlibRecovery.LassoProx
open OptlibRecovery.ProxViews

private lemma realSign_eq (x : ℝ) : Real.sign x = (SignType.sign x : ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, sign_neg hx]
  · simp
  · simp [Real.sign_of_pos hx, sign_pos hx]

private lemma softFormula (lam x : ℝ) :
    Real.sign x * max (|x|-lam) 0 = soft_thresholding lam x := by
  rw [realSign_eq, soft_thresholding, posPart_def]
  exact mul_comm _ _

variable {n : ℕ+} {t μ : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
theorem norm_one_proximal (lasso : h = fun y => μ • ∑ i : Fin n, ‖y i‖)
    (x xm : EuclideanSpace ℝ (Fin n)) (tpos : 0 < t) (μpos : 0 < μ)
    (minpoint : ∀ i : Fin n, xm i = Real.sign (x i) * max (|x i|-t*μ) 0) :
    prox_prop (t • h) x xm := by
  let lam := t*μ
  let g : Fin n → ℝ → EReal := fun _ => absolute_value_penalty lam
  have hp (i : Fin n) : IsProperExtendedRealFunction (g i) :=
    Function.toEReal_isProper (fun u:ℝ => lam*|u|)
  have hReal (u : EuclideanSpace ℝ (Fin n)) : (t • h) u = ∑ i : Fin n, lam*|u i| := by
    simp [lasso, lam, Finset.mul_sum, mul_assoc]
  have hSum : (t • h).toEReal = PiLp.separableSum g := by
    funext u
    change (((t • h) u : ℝ) : EReal) = ∑ i : Fin n, ((lam*|u i|:ℝ):EReal)
    rw [hReal]
    simpa using (ereal_coe_sum Finset.univ (fun i:Fin n => lam*|u i|))
  apply (mem_prox_toEReal_iff (t • h) x xm).mp
  rw [hSum]
  apply (mem_prox_separableSum_iff hp).mpr
  intro i
  change xm i ∈ prox[absolute_value_penalty lam] (x i)
  rw [prox_absolute_value_penalty_eq_singleton_soft_thresholding lam (mul_pos tpos μpos).le]
  exact (minpoint i).trans (softFormula lam (x i))
end OptlibRecovery.LassoProx
