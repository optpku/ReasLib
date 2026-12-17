/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cubic moment control by contraction of upper tails

If the upper tail beyond a threshold shrinks at least 63-fold when
the threshold is tripled, its cubic moment admits an absolute bound.
The constants are chosen for a simple application of Chebyshev's inequality.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ConvexVolume

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem integral_of_tail_comparison {X Y : Ω → ℝ}
    (hx : Integrable X μ) (hy : Integrable Y μ)
    (hn : ∀ x, 0 ≤ X x) (hm : ∀ x, 0 ≤ Y x)
    (h : ∀ t : ℝ, 0 < t → 63 * μ.real {x | t < Y x} ≤ μ.real {x | t < X x}) :
    (∫ x, X x ∂μ) = 0 ∨ 63 * (∫ x, Y x ∂μ) ≤ ∫ x, X x ∂μ := by
  rw [hx.integral_eq_integral_meas_lt (Eventually.of_forall hn),
    hy.integral_eq_integral_meas_lt (Eventually.of_forall hm)]
  by_cases hi : IntegrableOn (fun t : ℝ => μ.real {x | t < X x}) (Ioi 0)
  · right
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun _ =>
      mul_nonneg (by norm_num) measureReal_nonneg)) hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ht
  · exact Or.inl (integral_undef hi)

/-- Bound a positive-part moment by comparing with the tail of its excess
over a fixed level. -/
theorem cube_of_tail {Z : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hi : Integrable (fun x => Z x ^ 3) μ)
    (h : ∀ t : ℝ, 0 < t → a ≤ t →
      63 * μ.real {x | 3*t < Z x} ≤ μ.real {x | t < Z x}) :
    (∫ x, Z x ^ 3 ∂μ) ≤ 2 * 27 * a^3 * μ.real univ := by
  let X := fun x => max (Z x ^ 3) 0
  let Y := fun x => max (X x / 27 - a^3) 0
  have hx : Integrable X μ := hi.sup (integrable_const _)
  have hy : Integrable Y μ :=
    ((hx.div_const 27).sub (integrable_const _)).sup (integrable_const _)
  have hcomp (t : ℝ) (ht : 0 < t) :
      63 * μ.real {x | t < Y x} ≤ μ.real {x | t < X x} := by
    let r := (t + a^3) ^ ((↑(3:ℕ) : ℝ)⁻¹)
    have hr : 0 < r := by unfold r; positivity
    have he : r^3 = t + a^3 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
    have hmono : StrictMono (fun s : ℝ => s^3) := (show Odd 3 by decide).strictMono_pow
    have har : a ≤ r := hmono.le_iff_le.mp (by rw [he]; linarith)
    refine le_trans ?_ ((h r hr har).trans ?_)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine measureReal_mono ?_
      intro x hx'
      have h₀ : t < X x / 27 - a^3 :=
        (lt_max_iff.mp hx').resolve_right (not_lt.mpr ht.le)
      have h₁ : (3*r)^3 < X x := by rw [mul_pow, he]; linarith
      exact hmono.lt_iff_lt.mp ((lt_max_iff.mp h₁).resolve_right
        (not_lt.mpr (by positivity)))
    · refine measureReal_mono ?_
      intro x hx'
      have hh : r ^ 3 < Z x ^ 3 := hmono (show r < Z x from hx')
      exact (show t < Z x^3 by linarith [show 0 ≤ a ^ 3 by positivity]).trans_le
        (le_max_left _ _)
  have hnn (x) : 0 ≤ X x := le_max_right _ _
  have hmn (x) : 0 ≤ Y x := le_max_right _ _
  refine (integral_mono hi hx (fun _ => le_max_left _ _)).trans ?_
  rcases integral_of_tail_comparison hx hy hnn hmn hcomp with hzero|hsmall
  · rw [hzero]
    exact mul_nonneg (by positivity) measureReal_nonneg
  have ht : (∫ x, X x / 27 - a^3 ∂μ) ≤ ∫ x, Y x ∂μ :=
    integral_mono ((hx.div_const 27).sub (integrable_const _)) hy (fun _ => le_max_left _ _)
  rw [integral_sub (hx.div_const 27) (integrable_const _), integral_div, integral_const,
    smul_eq_mul] at ht
  have hb : 0 ≤ ∫ x, X x ∂μ := integral_nonneg hnn
  linarith only [ht, hsmall, hb]

end ConvexVolume
