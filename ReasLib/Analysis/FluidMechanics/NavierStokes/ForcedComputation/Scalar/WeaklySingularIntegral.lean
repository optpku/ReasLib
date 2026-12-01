/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Scalar/WeaklySingularIntegral.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReasLib.MeasureTheory.Integral.Volterra.InverseSqrt
import Mathlib.Util.TermReduce

@[expose] public section

namespace OAI.ForcedComputation.WeaklySingular

open Real MeasureTheory Set
open scoped Topology Interval

noncomputable def inverseSqrt := delta% @ReasLib.Volterra.inverseSqrt

theorem inverseSqrt_nonneg (r : ℝ) : 0 ≤ inverseSqrt r :=
  ReasLib.Volterra.inverseSqrt_nonneg r

theorem inverseSqrt_eq_rpow {r : ℝ} (hr : 0 ≤ r) :
    inverseSqrt r = r ^ (-(1 / 2 : ℝ)) :=
  ReasLib.Volterra.inverseSqrt_eq_rpow hr

theorem inverseSqrt_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable inverseSqrt volume 0 t :=
  ReasLib.Volterra.inverseSqrt_intervalIntegrable ht

theorem integral_inverseSqrt {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in 0..t, inverseSqrt r) = 2 * Real.sqrt t :=
  ReasLib.Volterra.integral_inverseSqrt ht

theorem inverseSqrt_sub_intervalIntegrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => inverseSqrt (t - s)) volume 0 t :=
  ReasLib.Volterra.inverseSqrt_sub_intervalIntegrable ht

theorem integral_inverseSqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, inverseSqrt (t - s)) = 2 * Real.sqrt t :=
  ReasLib.Volterra.integral_inverseSqrt_sub ht

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A measurable integrand dominated by the inverse-square-root kernel is integrable. -/
theorem intervalIntegrable_of_inverseSqrt_bound {t : ℝ} (ht : 0 ≤ t)
    (f : ℝ → E) (B : ℝ) (hm : AEStronglyMeasurable f (volume.restrict (Ioc 0 t)))
    (hb : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ B * inverseSqrt (t - s)) :
    IntervalIntegrable f volume 0 t :=
  ReasLib.Volterra.intervalIntegrable_of_inverseSqrt_bound E ht f B hm hb

/-- The exact square-root norm bound, including the zero-time endpoint. -/
theorem norm_integral_le_inverseSqrt {t : ℝ} (ht : 0 ≤ t) (f : ℝ → E) (B : ℝ)
    (hb : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ B * inverseSqrt (t - s)) :
    ‖∫ s in 0..t, f s‖ ≤ 2 * B * Real.sqrt t :=
  ReasLib.Volterra.norm_integral_le_inverseSqrt E ht f B hb

/-- The actual Volterra integral for an operator-valued kernel and a source curve. -/
noncomputable def volterra (K : ℝ → E →L[ℝ] E) (u : ℝ → E) (t : ℝ) : E :=
  delta% ReasLib.Volterra.volterra E K u t

theorem norm_volterra_le {t : ℝ} (ht : 0 ≤ t)
    (K : ℝ → E →L[ℝ] E) (u : ℝ → E) (C B : ℝ) (hC : 0 ≤ C)
    (hK : ∀ r ∈ Icc 0 t, ‖K r‖ ≤ C * inverseSqrt r)
    (hu : ∀ s ∈ Icc 0 t, ‖u s‖ ≤ B) :
    ‖volterra E K u t‖ ≤ 2 * C * B * Real.sqrt t :=
  ReasLib.Volterra.norm_volterra_le E ht K u C B hC hK hu

end OAI.ForcedComputation.WeaklySingular
