import ReasLib
import experiment.«optlib-merge».tests.DesingularizerRecovery
noncomputable section
open Set
-- Degenerate radii do not silently acquire a positivity assumption.
example : IsKLDesingularizer (fun t : ℝ => 3*t) (-1) ∧
    IsKLDesingularizer (fun t : ℝ => 3*t) 0 :=
  ⟨IsKLDesingularizer.linear (by norm_num) _,IsKLDesingularizer.linear (by norm_num) _⟩
-- The original family and the pointwise public positive theorem compose.
example {c : ℝ} (hc : 0 < c) : (fun t : ℝ => c⁻¹*t) (c/4) > 0 := by
  exact IsKLDesingularizer.pos (OptlibRecovery.KL.const_mul_special_concave c hc)
    ⟨by positivity,by linarith⟩
-- A later KL consumer can use a radius independent of the chosen slope.
example {a η t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo 0 η) :
    0 < (fun s : ℝ => a*s) t ∧ (fun s : ℝ => a*s) 0 = 0 :=
  ⟨(IsKLDesingularizer.linear ha η).pos ht,by simp⟩
