/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ShearFlows/Profiles.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Interval
import ReasLib.Analysis.FluidMechanics.NavierStokes.ShearFlows.Model

namespace OAI

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff Topology

namespace ShearFlows

def derivativeMask (a b c d p : ℝ) : ℝ → ℝ :=
  deriv (fun t => (t - p) * Real.smoothWindow a b c d t)

theorem derivativeMask_smooth (a b c d p : ℝ) :
    ContDiff ℝ ∞ (derivativeMask a b c d p) :=
  (contDiff_infty_iff_deriv.mp
    ((contDiff_id.sub contDiff_const).mul (Real.smoothWindow.contDiff a b c d))).2

theorem derivativeMask_compactSupport {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (p : ℝ) : HasCompactSupport (derivativeMask a b c d p) :=
  ((Real.smoothWindow.hasCompactSupport hab hcd).mul_left (f := fun t => t - p)).deriv

theorem derivativeMask_plateau {a b c d p t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Ioo b c) : derivativeMask a b c d p t = 1 := by
  have heq : (fun s => (s - p) * Real.smoothWindow a b c d s) =ᶠ[nhds t]
      (fun s => s - p) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [Real.smoothWindow.eq_one hab hcd ⟨hs.1.le, hs.2.le⟩, mul_one]
  exact (((hasDerivAt_id t).sub_const p).congr_of_eventuallyEq heq).deriv

theorem derivativeMask_integral_zero {a b c d A D : ℝ} (hab : a < b) (hcd : c < d)
    (hA : A ≤ a) (hD : d ≤ D) (p : ℝ) :
    (∫ t in A..D, derivativeMask a b c d p t) = 0 := by
  rw [derivativeMask, intervalIntegral.integral_deriv_eq_sub]
  · rw [Real.smoothWindow.eq_zero_of_le hab hA, Real.smoothWindow.eq_zero_of_ge hcd hD]
    ring
  · intro t _
    exact (((contDiff_id.sub contDiff_const).mul
      (Real.smoothWindow.contDiff a b c d)).differentiable (by simp)) t
  · exact (derivativeMask_smooth a b c d p).continuous.intervalIntegrable _ _

def stageStart (j : Fin 7) : ℚ := (2 * (j : ℕ) + 1) / 16

def stageFinish (j : Fin 7) : ℚ := (2 * (j : ℕ) + 2) / 16

theorem stage_intervals (j : Fin 7) :
    0 < stageStart j ∧ stageStart j < stageFinish j ∧ stageFinish j < 1 := by
  fin_cases j <;> norm_num [stageStart, stageFinish]

theorem stage_ordered (i j : Fin 7) (hij : i < j) : stageFinish i < stageStart j := by
  have hi : (i : ℕ) + 1 ≤ j := hij
  have hi' : (i : ℚ) + 1 ≤ j := by exact_mod_cast hi
  dsimp [stageFinish, stageStart]
  linarith

def standardSchedule : Schedule where
  start := stageStart
  finish := stageFinish
  intervals := stage_intervals
  ordered := stage_ordered
  progress j := Real.smoothStep (stageStart j) (stageFinish j)
  smooth j := Real.smoothStep.contDiff _ _
  monotone j := Real.smoothStep.monotone (by exact_mod_cast (stage_intervals j).2.1)
  range j t := Real.smoothStep.mem_Icc _ _ t
  before j t ht := Real.smoothStep.eq_zero (by exact_mod_cast (stage_intervals j).2.1) ht
  after j t ht := Real.smoothStep.eq_one (by exact_mod_cast (stage_intervals j).2.1) ht

theorem standardPulses_separated :
    ∀ t i j, Real.smoothPulse (stageStart i) (stageFinish i) t ≠ 0 →
      Real.smoothPulse (stageStart j) (stageFinish j) t ≠ 0 → i = j := by
  intro t i j hi hj
  have inside (k : Fin 7)
      (hk : Real.smoothPulse (stageStart k) (stageFinish k) t ≠ 0) :
      (stageStart k : ℝ) < t ∧ t < (stageFinish k : ℝ) := by
    have hab : (stageStart k : ℝ) < stageFinish k := by
      exact_mod_cast (stage_intervals k).2.1
    exact Real.smoothPulse.support_subset hab hk
  have hi' := inside i hi
  have hj' := inside j hj
  rcases lt_trichotomy i j with hij | hij | hij
  · have ho : (stageFinish i : ℝ) < stageStart j := by exact_mod_cast stage_ordered i j hij
    linarith
  · exact hij
  · have ho : (stageFinish j : ℝ) < stageStart i := by exact_mod_cast stage_ordered j i hij
    linarith

end ShearFlows

end

end OAI
