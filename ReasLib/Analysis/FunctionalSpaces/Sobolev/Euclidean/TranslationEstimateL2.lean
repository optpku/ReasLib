/-
Source: https://github.com/abenenson/rellich-kondrachov
-/

import ReasLib.Analysis.FunctionalSpaces.Sobolev.Euclidean.Translation
import ReasLib.Analysis.FunctionalSpaces.Sobolev.Euclidean.TranslationEstimate
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

/-!
# `RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.TranslationEstimateL2`

`L²` translation estimates for Euclidean `C¹_c` functions (and derived `H¹`) under invariant
measures.

This file lifts the pointwise fundamental-theorem-of-calculus bound from
`Euclidean.TranslationEstimate` to an `L²` bound using Tonelli and the measure-preserving property
of translations.

## Main results

- `enorm_translateL2_sub_toL2_le`: for `f ∈ C¹_c`, `‖τ_a f - f‖₂ ≤ ‖a‖ · ‖∇f‖₂` (as an `ℝ≥0∞`
  inequality on `L²` norms), under a right-invariant measure.
-/

namespace RellichKondrachov
namespace Analysis
namespace FunctionalSpaces
namespace Sobolev
namespace Euclidean

open scoped ENNReal MeasureTheory Topology
open MeasureTheory Set

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local instance instMeasurableSpaceE_SobolevEuclideanTranslationEstimateL2 :
    MeasurableSpace E := borel E
local instance instBorelSpaceE_SobolevEuclideanTranslationEstimateL2 :
    BorelSpace E := ⟨rfl⟩
local instance instOpensMeasurableSpaceE_SobolevEuclideanTranslationEstimateL2 :
    OpensMeasurableSpace E := by
  infer_instance
local instance instMeasurableAddE_SobolevEuclideanTranslationEstimateL2 : MeasurableAdd E := by
  infer_instance

variable (μ : Measure E) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]

/-- `L²` translation estimate for `C¹_c` functions under a right-invariant measure. -/
lemma enorm_translateL2_sub_toL2_le (a : E) (f : ↥(C1c (E := E))) :
    ‖translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) -
        toL2 (μ := μ) (E := E) f‖ₑ ≤
      ‖a‖ₑ * ‖toL2Grad (μ := μ) (E := E) f‖ₑ := by
  have hf : ⇑(toL2 (μ := μ) f) =ᵐ[μ] f.1 :=
    (memLp_of_mem_C1c (μ := μ) f.2).coeFn_toLp
  have ht := (translateL2_ae_eq (μ := μ) a (toL2 (μ := μ) f)).trans
    ((measurePreserving_add_right μ a).quasiMeasurePreserving.ae_eq_comp hf)
  have hg : ⇑(toL2Grad (μ := μ) f) =ᵐ[μ] grad f.1 :=
    (memLp_grad_of_mem_C1c (μ := μ) f.2).coeFn_toLp
  rw [Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (ht.sub hf)), eLpNorm_congr_ae hg]
  have hd : Continuous (fun y => fderiv ℝ f.1 y a) :=
    (f.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hu : Continuous (fun x => f.1 (x + a) - f.1 x) :=
    (f.2.1.continuous.comp (continuous_id.add continuous_const)).sub f.2.1.continuous
  refine (hd.eLpNorm_integral_translate_le
    (a := fun t : ℝ => t • a) (continuous_id.smul continuous_const)
    hd.aestronglyMeasurable hu.aestronglyMeasurable
    (fun x => f.2.1.sub_eq_integral_fderiv_segment x a)).trans ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hd.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [mul_comm]
  exact enorm_fderiv_apply_le_enorm_grad_mul _ _ _

/-- Real-norm form of `enorm_translateL2_sub_toL2_le`. -/
lemma norm_translateL2_sub_toL2_le (a : E) (f : ↥(C1c (E := E))) :
    ‖translateL2 (μ := μ) (F := ℝ) a (toL2 (μ := μ) (E := E) f) -
        toL2 (μ := μ) (E := E) f‖ ≤
      ‖a‖ * ‖toL2Grad (μ := μ) (E := E) f‖ := by
  have h := enorm_translateL2_sub_toL2_le (μ := μ) a f
  simpa [ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h


end

end

end Euclidean
end Sobolev
end FunctionalSpaces
end Analysis
end RellichKondrachov
