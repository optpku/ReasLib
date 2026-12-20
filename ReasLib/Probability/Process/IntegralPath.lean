/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.FundamentalTheorem
public import ReasLib.Probability.Process.FiniteVariation
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import ReasLib.MeasureTheory.Integral.Variation

/-!
# Indefinite integral paths and their variation

Integrating a locally integrable real function from zero to nonnegative time
gives a continuous path of locally bounded variation. Its total variation on
a compact interval is the integral of the absolute value of the integrand
there. The module also defines the accumulated drift of a real process by
integrating its sample paths in time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 21 and 25.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The continuous path obtained by integrating a locally volume-integrable real function from
zero to each nonnegative time. For other integrands this is the zero path. -/
@[expose] noncomputable def indefiniteIntegralPath (f : ℝ → ℝ) : ContinuousMap NNReal ℝ :=
  @dite _ (LocallyIntegrable f volume) (Classical.propDecidable _)
    (fun hf ↦
      { toFun := fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s
        continuous_toFun :=
          (intervalIntegral.continuous_primitive_of_locallyIntegrable hf).comp
            continuous_subtype_val })
    (fun _ ↦ 0)

/-- For a locally volume-integrable real function, the value of its integral path at time `t`
is the interval integral from zero to `t`. -/
theorem indefiniteIntegralPath_apply_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (t : NNReal) :
    indefiniteIntegralPath f t = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  -- Rewrite through the totalized definition of `indefiniteIntegralPath`.
  simp [indefiniteIntegralPath, hf]

/-- The integral path of a locally volume-integrable real function has locally bounded variation
on `[0, ∞)`. -/
theorem locallyBoundedVariationOn_univ_indefiniteIntegralPath
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyBoundedVariationOn (indefiniteIntegralPath f) univ := by
  -- It is enough to show bounded variation on each initial interval `[0, t]`.
  rw [locallyBoundedVariationOn_univ_iff_forall_boundedVariationOn_Icc_zero]
  intro t
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
  have hft : IntervalIntegrable f volume (0 : ℝ) t := by
    exact (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hF_bv : BoundedVariationOn F (Set.Icc (0 : ℝ) (t : ℝ)) := by
    -- Absolute continuity of the primitive on `[0, t]` yields bounded variation there.
    have hF_ac : AbsolutelyContinuousOnInterval F 0 t := by
      simpa [F] using hft.absolutelyContinuousOnInterval_intervalIntegral (by simp)
    simpa [uIcc_of_le t.2] using hF_ac.boundedVariationOn
  have hEq :
      EqOn (indefiniteIntegralPath f) (fun x : NNReal ↦ F x) (Icc 0 t) := by
    -- On nonnegative times the path is exactly the primitive.
    intro x hx
    simpa [F] using indefiniteIntegralPath_apply_of_locallyIntegrable hf x
  have hcomp :
      eVariationOn (indefiniteIntegralPath f) (Icc 0 t) ≤
        eVariationOn F (Set.Icc (0 : ℝ) (t : ℝ)) := by
    -- Compare the `NNReal`-indexed path with the real primitive through the monotone coercion.
    calc
      eVariationOn (indefiniteIntegralPath f) (Icc 0 t) =
          eVariationOn (fun x : NNReal ↦ F x) (Icc 0 t) :=
        eVariationOn.eq_of_eqOn hEq
      _ ≤ eVariationOn F (Set.Icc (0 : ℝ) (t : ℝ)) := by
        apply eVariationOn.comp_le_of_monotoneOn F (fun x : NNReal ↦ (x : ℝ))
        · intro x hx y hy hxy
          exact_mod_cast hxy
        · intro x hx
          simpa using hx
  exact (hcomp.trans_lt (lt_top_iff_ne_top.mpr hF_bv)).ne

/-- For a locally volume-integrable density, the variation of its nonnegative-time integral
path on `[0, t]` equals the variation of the real primitive on the corresponding real interval. -/
theorem eVariationOn_indefiniteIntegralPath_eq {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (t : NNReal) :
    eVariationOn (indefiniteIntegralPath f) (Set.Icc 0 t) =
      eVariationOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) (Set.Icc (0 : ℝ) (t : ℝ)) := by
  have hEq :
      EqOn (indefiniteIntegralPath f)
        (fun x : NNReal ↦ ∫ s in (0 : ℝ)..(x : ℝ), f s) (Set.Icc 0 t) := by
    intro x _
    exact indefiniteIntegralPath_apply_of_locallyIntegrable hf x
  have hImage :
      (fun x : NNReal ↦ (x : ℝ)) '' Set.Icc 0 t = Set.Icc (0 : ℝ) (t : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, NNReal.coe_le_coe.mpr hx.2⟩
    · intro hy
      exact ⟨⟨y, hy.1⟩, ⟨bot_le, NNReal.coe_le_coe.mp hy.2⟩, rfl⟩
  -- Transport variation through the monotone coercion `NNReal → ℝ`.
  calc
    eVariationOn (indefiniteIntegralPath f) (Set.Icc 0 t) =
        eVariationOn (fun x : NNReal ↦ ∫ s in (0 : ℝ)..(x : ℝ), f s) (Set.Icc 0 t) :=
      eVariationOn.eq_of_eqOn hEq
    _ = eVariationOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s)
          ((fun x : NNReal ↦ (x : ℝ)) '' Set.Icc 0 t) := by
      simpa only [Function.comp_def] using
        eVariationOn.comp_eq_of_monotoneOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s)
          (t := Set.Icc 0 t) (fun x : NNReal ↦ (x : ℝ)) (NNReal.coe_mono.monotoneOn _)
    _ = eVariationOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) (Set.Icc (0 : ℝ) (t : ℝ)) := by
      rw [hImage]

/-- The first variation of the integral path of a locally volume-integrable real density
is the integral of its absolute value from zero to the given nonnegative time. -/
theorem variationProcess_indefiniteIntegralPath_eq_integral_abs
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (t : NNReal) :
    ContinuousMap.variationProcess (indefiniteIntegralPath f) t = ∫ s in (0 : ℝ)..(t : ℝ), |f s| := by
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  rw [ContinuousMap.variationProcess_apply, eVariationOn_indefiniteIntegralPath_eq hf]
  calc
    (eVariationOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) (Icc 0 (t : ℝ))).toReal =
        variationOnFromTo (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) univ 0 (t : ℝ) := by
      simpa only [univ_inter] using!
        (variationOnFromTo.eq_of_le (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) univ ht).symm
    _ = ∫ s in (0 : ℝ)..(t : ℝ), |f s| :=
      intervalIntegral.variationOnFromTo_primitive_eq_integral_abs hf ht

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The accumulated drift of a real-valued process, obtained by integrating each sample path
over `[0, t]`. For locally integrable paths this gives the finite-variation drift part. -/
@[expose] noncomputable def driftIntegralProcess (b : NNReal → Ω → ℝ) : NNReal → Ω → ℝ :=
  fun t ω ↦ ∫ s in Set.Icc (0 : ℝ) (t : ℝ), b s.toNNReal ω

/-- At time `t` and sample `ω`, the accumulated drift is the Lebesgue integral of
`s ↦ b s.toNNReal ω` over `[0, t]`. -/
@[simp] theorem driftIntegralProcess_apply (b : NNReal → Ω → ℝ) (t : NNReal) (ω : Ω) :
    driftIntegralProcess b t ω =
      ∫ s in Set.Icc (0 : ℝ) (t : ℝ), b s.toNNReal ω :=
  rfl

end ProbabilityTheory
