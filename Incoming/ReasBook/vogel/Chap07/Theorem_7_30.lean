/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.GcvAsymptotics

/-!
# GCV for TSVD Regularization

Expected GCV cutoffs are compared with cutoffs minimizing expected squared
estimation error under the stated TSVD model.
-/

open scoped TsvdEstimation.Notation
open TsvdEstimation

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} {F : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/- vogel | Chap07.Theorem_7_30 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_30
Theorem 7.30 (GCV for TSVD Regularization), Curtis R. Vogel,
Computational Methods for Inverse Problems (2002). The vanishing-nullspace
hypothesis is included in the comparison with the estimation benchmark (7.63).
-/
#check (_root_.TsvdGcv.IsOptimalFamilyEventually.isAsymptoticallyOptimal :
    ∀ (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F)
    (Rtsvd : ℕ → ℕ → F →L[ℝ] H)
    (mV mE : ℕ → ℕ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (h_noise_memLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (h_noise_meanZero : ∀ n, ∫ ω, η n ω ∂μ = 0)
    (h_noise_modeVariance :
      ∀ n i,
        ∫ ω,
          (inner ℝ ((S n).leftBasis ((S n).natIndex (h_length n) i) : F) (η n ω)) ^ 2 ∂μ =
            σ ^ 2 / (n : ℝ))
    (h_singularDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_tsvd : IsTsvdReconstructionFamily K S h_length Rtsvd)
    (h_vanishingNullspaceComponent :
      FilterRegularization.HasVanishingNullspaceComponent K fTrue)
    (h_gcvOptimal : TsvdGcv.IsOptimalFamilyEventually μ K Rtsvd fTrue η mV)
    (h_estOptimal :
      ParameterChoice.IsOptimalParameterFamily
        (expectedSqErrorObjective μ K Rtsvd fTrue η)
        𝒵
        mE),
    ParameterChoice.IsAsymptoticallyOptimal
      (fun n ↦ (mV n : ℝ))
      (fun n ↦ (mE n : ℝ)))

end
