/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ReasLib.Analysis.Convolution.Compactness

/-!
# Finite convolution nets in Vogel

The checks record the fixed-kernel approximation theorem and the restriction
distance estimate used in the BV compactness argument.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Convolution

namespace VariationalRegularization

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.KernelApproximation
A fixed compactly supported `C¹` real kernel has finite `L¹(Ω)` nets on every ambient
`L¹` ball for a bounded open domain of finite measure. The centers come from the
Arzelà–Ascoli image itself.
-/
#check (@_root_.MeasureTheory.exists_finite_convolution_l1_net :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (domainMeasure Ω)]
    (_hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (R : ℝ) {ε : ℝ} (_hε : 0 < ε),
    ∃ t : Set (Lp ℝ 1 (domainMeasure Ω)), t.Finite ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f), (∫ x, ‖f x‖) ≤ R →
        ∃ v ∈ t, dist (restrictL1 Ω (ρ ⋆ f)
          ((hρ.continuous.integrable_of_hasCompactSupport hc).integrable_convolution
            (ContinuousLinearMap.lsmul ℝ ℝ) hf)) v < ε)

#check @_root_.VariationalRegularization.restrictL1
#check (@_root_.VariationalRegularization.dist_restrictL1_le_integral :
  ∀ {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : Lp ℝ 1 (domainMeasure Ω)) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hf : Integrable f) (hg : Integrable g)
    (_hu : u =ᵐ[domainMeasure Ω] f),
    dist u (restrictL1 Ω g hg) ≤ ∫ x, ‖f x - g x‖)

end VariationalRegularization
