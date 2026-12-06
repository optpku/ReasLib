/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed
public import ReasLib.Analysis.Distribution.TotalVariation.Weak
public import ReasLib.MeasureTheory.Function.Lp

/-!
# Weak lower semicontinuity of total variation

Total variation is the supremum of the pairings with fixed admissible divergence
fields. These pairings are weakly continuous before coercion to the extended
reals, giving weak lower semicontinuity on `L¹(Ω)`. On a finite-measure domain
the continuous linear inclusion into `L¹(Ω)` transports weak `Lᵖ(Ω)`
convergence to weak `L¹(Ω)` convergence.
-/

public section

noncomputable section

namespace VariationalRegularization

/- vogel | Chap08.Theorem_8_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_18
Theorem 8.18. If a sequence converges weakly in `L^p(Ω)` for `1 ≤ p < ∞`, then the
Chapter 8 total-variation functional of its canonical `L¹(Ω)` images satisfies the
corresponding liminf inequality. -/
#check (@_root_.VariationalRegularization.totalVariation_le_liminf_of_tendsto_weakLp :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact (1 ≤ p)] [Fact (p < (⊤ : ENNReal))]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {f : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ p (domainMeasure Ω)},
    Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) (f n))
      Filter.atTop
      (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ p (domainMeasure Ω)) g)) →
    totalVariation
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out) g) ≤
      Filter.liminf
        (fun n ↦ totalVariation
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (show (1 : ENNReal) ≤ p from Fact.out)
            (f n)))
        Filter.atTop)

/- Lower semicontinuity of total variation on the weak topology of `L¹(Ω)`. -/
#check (@_root_.VariationalRegularization.totalVariation_lowerSemicontinuous_weakL1 :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    LowerSemicontinuous
      (fun x : WeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) ↦
        totalVariation ((toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))).symm x)))

/- The total-variation liminf inequality for weakly convergent sequences in `L¹(Ω)`. -/
#check (@_root_.VariationalRegularization.totalVariation_le_liminf_of_tendsto_weakL1 :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)},
    Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) (f n))
      Filter.atTop
      (nhds (toWeakSpace ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) g)) →
    totalVariation g ≤ Filter.liminf (fun n ↦ totalVariation (f n)) Filter.atTop)

/- Canonical linearity and finite-measure estimates for the inclusion into L¹. -/
#check @_root_.MeasureTheory.Lp.inclusionContinuousLinear
#check @_root_.MeasureTheory.Lp.inclusionContinuousLinear_apply
#check @_root_.MeasureTheory.Lp.norm_inclusionLinear_le

end VariationalRegularization
