/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.MellinTransform.Tail
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Fractional parts in the Abel integral

The bounded measurable weight provides both analyticity on the right
half-plane and a remainder estimate for any positive lower limit.
-/

@[expose] public section

open scoped Topology
open Set Filter MeasureTheory Complex Asymptotics

noncomputable def zetaAbelFractKernel (s : ℂ) (u : ℝ) : ℂ :=
  ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)

namespace ZetaAbelFractKernel

theorem norm_fract_le (u : ℝ) : ‖((Int.fract u : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_eq_abs, Int.abs_fract]
  exact (Int.fract_lt_one u).le

theorem locallyIntegrable_fract : LocallyIntegrable (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) :=
  (locallyIntegrable_const (1 : ℝ)).mono measurable_fract.complex_ofReal.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by simpa only [norm_one] using norm_fract_le u)

theorem isBigO_fract :
    (fun x : ℝ ↦ ((Int.fract x : ℝ) : ℂ)) =O[atTop] fun x ↦ x ^ (0 : ℝ) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simpa using norm_fract_le x)

theorem intervalIntegrable (s : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (zetaAbelFractKernel s) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
    (locallyIntegrable_fract.integrableOn_isCompact isCompact_Icc).mul_continuousOn
      (continuous_ofReal.continuousOn.cpow continuousOn_const fun _ hu ↦
        ofReal_mem_slitPlane.mpr (ha.trans_le hu.1)) isCompact_Icc

variable {a : ℝ} {s : ℂ}

theorem integrableOn_Ioi (ha : 0 < a) (hs : 0 < s.re) :
    IntegrableOn (zetaAbelFractKernel s) (Ioi a) :=
  mellinTail.integrableOn ha locallyIntegrable_fract isBigO_fract hs

theorem norm_integral_Ioi_le (ha : 0 < a) (hs : 0 < s.re) :
    ‖∫ u in Ioi a, zetaAbelFractKernel s u‖ ≤ a ^ (-s.re) / s.re := by
  simpa only [mellinTail, zetaAbelFractKernel, one_mul] using mellinTail.norm_le (f := fun x ↦ ((Int.fract x : ℝ) : ℂ))
    ha (fun x _ ↦ norm_fract_le x) hs

theorem integral_analytic (ha : 0 < a) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ u in Ioi a, zetaAbelFractKernel z u) {s | 0 < s.re} :=
  mellinTail.analyticOnNhd ha locallyIntegrable_fract isBigO_fract

end ZetaAbelFractKernel
