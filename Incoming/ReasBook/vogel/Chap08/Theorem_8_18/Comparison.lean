/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.MeasureTheory.Function.Lp
public import ReasLib.MeasureTheory.Measure.EuclideanDomain
public import ReasLib.Analysis.Distribution.AdmissibleTestField

/-!
# The `Lᵖ` to `L¹` inclusion on open Euclidean domains

On a finite-measure domain, the canonical inclusion for `1 ≤ p` preserves
the underlying almost-everywhere equivalence class.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

section

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  {p : ENNReal} [Fact (1 ≤ p)] [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/- vogel | Chap08.Theorem_8_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_18.Comparison
The canonical inclusion from `L^p(Ω)` to `L¹(Ω)` on a finite-measure domain. -/
#check (_root_.MeasureTheory.Lp.inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) :
  MeasureTheory.Lp ℝ p (domainMeasure Ω) → MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

#check (_root_.MeasureTheory.Lp.coe_inclusionContinuousLinear (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out) :
  ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
    ((MeasureTheory.Lp.inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) f :
        MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
      (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
    (f : (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ))

#check (_root_.MeasureTheory.Lp.inclusion_ae_eq (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out) :
  ∀ f : MeasureTheory.Lp ℝ p (domainMeasure Ω),
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) f :
      MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) =ᵐ[domainMeasure Ω] f)

end

/-- The canonical inclusion from `L^p(Ω)` to `L¹(Ω)` on a finite-measure domain. -/
def lpToL1
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact (1 ≤ p)] [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    MeasureTheory.Lp ℝ 1 (domainMeasure Ω) :=
  MeasureTheory.Lp.inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) f

/-- `lpToL1` preserves the underlying almost-everywhere equivalence class. -/
@[simp] theorem lpToL1_toAEEqFun
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact (1 ≤ p)] [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    ((lpToL1 f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      (f : (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
  simpa only [lpToL1, MeasureTheory.Lp.inclusionContinuousLinear_apply] using
    MeasureTheory.Lp.coe_inclusionContinuousLinear (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f

/-- The `L¹(Ω)` image produced by `lpToL1` agrees almost everywhere with the original
`L^p(Ω)` representative. -/
theorem lpToL1_ae_eq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact (1 ≤ p)] [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
    lpToL1 f =ᵐ[domainMeasure Ω] f := by
  exact MeasureTheory.Lp.inclusion_ae_eq (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out) f

end VariationalRegularization
