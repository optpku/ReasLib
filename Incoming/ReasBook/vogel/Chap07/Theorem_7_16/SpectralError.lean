/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.SpectralError

/-!
# The exact TSVD estimation-error decomposition

Orthogonality separates each retained mode's noise from the omitted signal.
Parseval's identity separates the nullspace floor from the full coefficient
series. Under the two algebraic decay laws, the expected squared error is
therefore the nullspace floor plus a power-series tail and a finite power sum.

Only second moments of the retained modes are used. No moment assumption
on the rest of the infinite singular system is needed for these identities.
-/

open MeasureTheory
open scoped BigOperators

universe u v

section

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

#check (_root_.TsvdEstimation.norm_sq_eq_nullspace_add_coefficients :
  ∀ {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (hlen : S.length = ⊤) (f : H),
    ‖f‖ ^ 2 = ‖FilterRegularization.nullspaceComponent K f‖ ^ 2 +
      ∑' i : ℕ, (inner ℝ (S.rightBasis (S.natIndex hlen i) : H) f) ^ 2)

#check (_root_.TsvdEstimation.expectedSqErrorObjective_eq_finite_power_sums :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (hlen : ∀ n, (S n).length = ⊤) (f : H) {b c p q σ : ℝ}
    (η : ℕ → Ω → F) (R : ℕ → ℕ → F →L[ℝ] H)
    (_ : TsvdEstimation.IsTsvdReconstructionFamily K S hlen R)
    (_ : ∀ n, MemLp (η n) 2 μ)
    (_ : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (hlen n) c p)
    (_ : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (hlen n) f b q)
    {n m : ℕ}
    (_ : ∀ i < m, ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (hlen n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)),
    TsvdEstimation.expectedSqErrorObjective μ K R f η n m =
      ‖f‖ ^ 2 - b * (∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ (-q)) +
        (σ ^ 2 / ((n : ℝ) * c)) * ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ p)

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16.SpectralError -/
#check (_root_.TsvdEstimation.expectedSqErrorObjective_eq_nullspace_add_tail_add_sum :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (hlen : ∀ n, (S n).length = ⊤) (f : H) {b c p q σ : ℝ} (_ : 1 < q)
    (η : ℕ → Ω → F) (R : ℕ → ℕ → F →L[ℝ] H)
    (_ : TsvdEstimation.IsTsvdReconstructionFamily K S hlen R)
    (_ : ∀ n, MemLp (η n) 2 μ)
    (_ : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (hlen n) c p)
    (_ : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (hlen n) f b q)
    {n m : ℕ}
    (_ : ∀ i < m, ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (hlen n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ)),
    TsvdEstimation.expectedSqErrorObjective μ K R f η n m =
      ‖FilterRegularization.nullspaceComponent (K n) f‖ ^ 2 +
        (b * (∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q)) +
        (σ ^ 2 / ((n : ℝ) * c)) * ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ p))

end
