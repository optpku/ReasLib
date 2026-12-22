/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/Material/Clock.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.Support.TransitionClock
import ReasLib.Analysis.FluidMechanics.NavierStokes.Material.Model

namespace OAI

namespace Alternating
open scoped Topology

theorem clock_deriv_nonneg (t : ℝ) : 0 ≤ deriv OAI.transitionClock t := OAI.transitionClock.monotone.deriv_nonneg

theorem clock_deriv_collar (n : ℕ) {t : ℝ} (ht : t < 1 / 4 ∨ 3 / 4 < t) :
    iteratedDeriv (n + 1) OAI.transitionClock t = 0 := by
  rcases ht with ht | ht
  · have he : OAI.transitionClock =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact OAI.transitionClock.zero hs.le
    simpa [iteratedDeriv_const] using he.iteratedDeriv_eq (n + 1)
  · have he : OAI.transitionClock =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact OAI.transitionClock.one hs.le
    simpa [iteratedDeriv_const] using he.iteratedDeriv_eq (n + 1)

theorem clock_deriv_support (n : ℕ) :
    tsupport (iteratedDeriv (n + 1) OAI.transitionClock) ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have hor : t < 1 / 4 ∨ 3 / 4 < t := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hn
  exact ht (clock_deriv_collar n hor)

theorem clock_deriv_compact (n : ℕ) : HasCompactSupport (iteratedDeriv (n + 1) OAI.transitionClock) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (clock_deriv_support n)

theorem clock_derivatives_bounded (n : ℕ) : ∃ M : ℝ, 0 < M ∧
    ∀ t : ℝ, |iteratedDeriv n OAI.transitionClock t| ≤ M := by
  cases n with
  | zero =>
    exact ⟨1, by norm_num, fun t => by simpa [abs_of_nonneg (OAI.transitionClock.mem t).1] using (OAI.transitionClock.mem t).2⟩
  | succ n =>
    have hc := OAI.transitionClock.smooth.continuous_iteratedDeriv (n + 1)
      (by exact_mod_cast (le_top : (n + 1 : ℕ∞) ≤ ⊤))
    obtain ⟨M, hM, hbound⟩ := ((clock_deriv_compact n).isCompact_range hc).isBounded.exists_pos_norm_le
    exact ⟨M, hM, fun t => by simpa using hbound _ ⟨t, rfl⟩⟩

theorem clock_total_progress : ∫ t : ℝ in (0 : ℝ)..1, deriv OAI.transitionClock t = 1 := by
  have hc := OAI.transitionClock.smooth.continuous_deriv (by norm_num)
  rw [intervalIntegral.integral_deriv_eq_sub' OAI.transitionClock rfl
    (fun x _ => OAI.transitionClock.smooth.differentiable (by norm_num) x) hc.continuousOn]
  rw [OAI.transitionClock.one (by norm_num), OAI.transitionClock.zero (by norm_num)]
  norm_num

end Alternating

end OAI
