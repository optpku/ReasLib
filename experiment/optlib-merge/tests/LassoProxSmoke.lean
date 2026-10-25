import ReasLib
import Mathlib.Data.Sign.Basic
import experiment.«optlib-merge».tests.LassoProxRecovery
noncomputable section
open Set OptlibRecovery.ProxViews OptlibRecovery.LassoProx

-- A LASSO coordinate update is a genuine proximal point in the Euclidean norm.
example {n : ℕ+} (x : EuclideanSpace ℝ (Fin n)) :
    prox_prop ((1:ℝ) • (fun y : EuclideanSpace ℝ (Fin n) => (2:ℝ) • ∑ i : Fin n, ‖y i‖)) x
      (WithLp.toLp 2 (fun i => Real.sign (x i) * max (|x i|-(1:ℝ)*2) 0)) := by
  apply norm_one_proximal (n:=n) (t:=1) (μ:=2) rfl x _ (by norm_num) (by norm_num)
  intro i
  rfl
example (x : ℝ) : prox[absolute_value_penalty 0] x = {x} := by
  simpa [soft_thresholding, posPart_of_nonneg (abs_nonneg x)] using
    prox_absolute_value_penalty_eq_singleton_soft_thresholding 0 le_rfl x
example : prox[absolute_value_penalty 2] (2:ℝ) = {0} := by
  simpa [soft_thresholding] using
    prox_absolute_value_penalty_eq_singleton_soft_thresholding 2 (by norm_num) 2
example : prox[absolute_value_penalty 2] (-2:ℝ) = {0} := by
  simpa [soft_thresholding] using
    prox_absolute_value_penalty_eq_singleton_soft_thresholding 2 (by norm_num) (-2)
example : prox[absolute_value_penalty 2] (0:ℝ) = {0} := by
  simpa [soft_thresholding] using
    prox_absolute_value_penalty_eq_singleton_soft_thresholding 2 (by norm_num) 0
example (x y : PiLp 2 (fun _ : Fin 0 => ℝ)) :
    y ∈ prox[PiLp.separableSum (fun _ : Fin 0 => absolute_value_penalty 0)] x := by
  apply (mem_prox_separableSum_iff (fun _ => Function.toEReal_isProper (fun u:ℝ => 0*|u|))).mpr
  intro i
  exact Fin.elim0 i
-- Negative thresholds lie outside the scalar theorem's nonnegative hypothesis.
example : ¬ IsMinOn (fun u:ℝ => -|u|+‖u‖^2/2) univ 0 := by
  intro h
  have h1 := h (mem_univ (1:ℝ))
  norm_num at h1
