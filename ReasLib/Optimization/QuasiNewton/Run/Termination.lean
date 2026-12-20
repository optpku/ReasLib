/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.Run

/-!
# Stationary tails of quasi-Newton runs

Once the recorded gradient norm is at most the stopping tolerance, the
stationary continuation rule keeps every later iterate equal to the
stopping point. Uniqueness of the gradient at that point also fixes every
later recorded gradient.
-/

public section

namespace QuasiNewton.Run

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {ε : ℝ} {x : ℕ → E} {H : ℕ → E →ₗ[ℝ] E}
    {g d : ℕ → E} {α : ℕ → ℝ}

/-- Starting at any index where the stopping test holds, all subsequent iterates and their
recorded gradients agree with the values at the stopping index. -/
theorem stationary_tail (run : Run f ε x H g d α) {k t : ℕ}
    (hk : ‖g k‖ ≤ ε) (hkt : k ≤ t) : x t = x k ∧ g t = g k := by
  induction t, hkt using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ t ht ih =>
      have hxt := run.stationaryContinuation t (ih.2 ▸ hk)
      have hnext : HasGradientAt f (g (t+1)) (x t) := hxt ▸ run.hasGradientAt (t+1)
      exact ⟨hxt.trans ih.1, (hnext.unique (run.hasGradientAt t)).trans ih.2⟩

end QuasiNewton.Run
