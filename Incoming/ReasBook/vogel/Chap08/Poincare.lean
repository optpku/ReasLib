/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import ReasLib.Analysis.InverseProblems.VariationalObjective
public import ReasLib.Analysis.Distribution.TotalVariation.Poincare
public import ReasLib.Analysis.Normed.Operator.BoundedLinearMap
public import ReasLib.MeasureTheory.Function.Lp

/-!
# Mean-value Poincaré inequality and the estimate for constants

The shared Poincaré condition controls the part with zero mean. A bounded
linear map that detects constants then gives an estimate for the whole function.
-/

public section
noncomputable section
namespace VariationalRegularization

/- vogel | Chap08.Poincare | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Poincare
Mean-value Poincaré inequality for the total variation seminorm in `Lᵖ`. -/
#check (@_root_.VariationalRegularization.HasLpTVPoincare :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (p : ENNReal) [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)], Prop)

#check (@_root_.MeasureTheory.Lp.mean :
  ∀ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)],
    MeasureTheory.Lp ℝ p μ → ℝ)

#check (@_root_.VariationalRegularization.HasLpTVPoincare.centered_norm_le :
  ∀ {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)],
    HasLpTVPoincare Ω p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) (V : ℝ),
      totalVariation (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out) f) ≤ (V : EReal) →
      ‖f - MeasureTheory.Lp.mean f • MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)‖ ≤ C * V)

#check (@_root_.ContinuousLinearMap.norm_le_of_norm_sub_smul_le :
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : X →L[ℝ] Y) (one f : X) (m P : ℝ),
    K one ≠ 0 → ‖f - m • one‖ ≤ P →
    ‖f‖ ≤ P + ((‖K f‖ + ‖K‖ * P) / ‖K one‖) * ‖one‖)

/-- The scalar average of an `Lᵖ` function on the domain, computed through its
canonical `L¹` representative. -/
@[expose] def lpDomainMean {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω)) : ℝ :=
  MeasureTheory.Lp.mean f

/-- A bound on the zero-mean part and a linear operator that detects constants
control the norm of the whole function. -/
theorem norm_le_of_centered_norm_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : X →L[ℝ] Y) (one f : X) (m P : ℝ)
    (hKone : K one ≠ 0) (hcenter : ‖f - m • one‖ ≤ P) :
    ‖f‖ ≤ P + ((‖K f‖ + ‖K‖ * P) / ‖K one‖) * ‖one‖ :=
  ContinuousLinearMap.norm_le_of_norm_sub_smul_le K one f m P hKone hcenter

end VariationalRegularization
