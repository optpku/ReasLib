/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Normed
public import ReasLib.Analysis.Distribution.TotalVariation

/-!
# BV projections and lower semicontinuity of total variation

The projection from `BV(Ω)` to its underlying `L¹(Ω)` space is linear and continuous,
with operator norm at most one for the BV norm.
Total variation is the pointwise supremum of the admissible divergence pairings cast to
`EReal`, each lower semicontinuous in strong `L¹(Ω)`. This gives lower semicontinuity of
total variation and the liminf bound along strongly convergent sequences.
-/

namespace VariationalRegularization

#check (@_root_.VariationalRegularization.BV.toL1Linear :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    BV(Ω) →ₗ[ℝ] MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

#check (@_root_.VariationalRegularization.BV.toL1ContinuousLinear :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    BV(Ω) →L[ℝ] MeasureTheory.Lp ℝ 1 (domainMeasure Ω))

#check (@_root_.VariationalRegularization.BV.norm_toL1ContinuousLinear_le :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    ‖BV.toL1ContinuousLinear (Ω := Ω)‖ ≤ 1)

#check (@_root_.VariationalRegularization.admissibleDivergencePairingL1CLM_lowerSemicontinuous :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (v : AdmissibleTestField Ω),
    LowerSemicontinuous
      (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦
        (admissibleDivergencePairingL1CLM v f : EReal)))

#check (@_root_.VariationalRegularization.totalVariation_eq_iSup :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦ totalVariation f) =
      fun f ↦ ⨆ v : AdmissibleTestField Ω, (admissibleDivergencePairingL1CLM v f : EReal))

#check (@_root_.VariationalRegularization.totalVariation_lowerSemicontinuous :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))},
    LowerSemicontinuous (fun f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) ↦ totalVariation f))

/- vogel | Chap08.Theorem_8_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_15.Banach -/
#check (@_root_.VariationalRegularization.lpTotalVariation_le_liminf_of_tendstoL1 :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℕ → MeasureTheory.Lp ℝ 1 (domainMeasure Ω)}
    {g : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)},
    Filter.Tendsto u Filter.atTop (nhds g) →
      totalVariation g ≤ Filter.liminf (fun n ↦ totalVariation (u n)) Filter.atTop)

end VariationalRegularization
