/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import ReasLib.Analysis.Distribution.TotalVariation.Basic
public import ReasLib.MeasureTheory.Function.Lp

/-!
# Mean-value Poincaré inequalities for total variation

On an open Euclidean domain of finite measure, a mean-value Poincaré inequality
bounds the norm of a real `Lᵖ` function after subtracting its mean by a multiple
of its distributional total variation.
-/

public section

noncomputable section

namespace VariationalRegularization

/-- The mean-value Poincaré inequality for the TV seminorm in `Lᵖ`.
It is an explicit domain regularity hypothesis, as available on connected
bounded Lipschitz domains below the BV critical exponent. Boundedness of an
arbitrary open domain alone is insufficient: TV vanishes on a separate
constant on each connected component. The extended-real formulation also
covers functions with infinite variation. -/
@[expose] def HasLpTVPoincare {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (p : ENNReal) [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
    ((‖f - MeasureTheory.Lp.mean f • MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)‖ : ℝ) : EReal) ≤
      (C : EReal) * totalVariation
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f)

/-- Under the mean-value TV Poincaré inequality, one nonnegative constant bounds the
centered `Lᵖ` norm by that constant times any real upper bound on the total variation. -/
lemma HasLpTVPoincare.centered_norm_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h : HasLpTVPoincare Ω p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) (V : ℝ),
      totalVariation
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ (V : EReal) →
      ‖f - MeasureTheory.Lp.mean f • MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)‖ ≤ C * V := by
  obtain ⟨C, hC, hP⟩ := h
  refine ⟨C, hC, ?_⟩
  intro f V hV
  have hmul := mul_le_mul_of_nonneg_left hV
    (show (0 : EReal) ≤ (C : EReal) by exact_mod_cast hC)
  have hbound := (hP f).trans hmul
  exact_mod_cast hbound

end VariationalRegularization
