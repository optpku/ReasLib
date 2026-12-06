/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.ErrorAsymptotics

/-!
# The asymptotic TSVD estimation error in equation (7.64)

The two indices in the optimality window are asymptotically equivalent to
the real-valued profile in equation (7.63). Transporting the power-sum and
power-tail estimates along either index gives the same leading error term.
The algebraic profile identities identify its coefficient with
`optimalErrorConstant`, and nonnegativity permits adding any nullspace floor.

The spectral theorem at the end only requires noise moments for the modes
actually retained along the chosen truncation family.
-/

open Filter Asymptotics
open scoped Topology BigOperators

namespace TsvdEstimation

#check (@_root_.Real.sum_range_succ_rpow_isEquivalent :
  ∀ {p : ℝ} (hp : 0 < p),
    IsEquivalent atTop (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p)
      (fun m ↦ (m : ℝ) ^ (p + 1) / (p + 1)))

#check (@_root_.Real.rpowTail_isEquivalent :
  ∀ {q : ℝ} (hq : 1 < q),
    IsEquivalent atTop (fun m : ℕ ↦ ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ) ^ (-q))
      (fun m ↦ (m : ℝ) ^ (1 - q) / (q - 1)))

#check (@_root_.TsvdEstimation.scalarError_isEquivalent :
  ∀ {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 1 < q)
    {M : ℕ → ℝ} (hMnonneg : ∀ n, 0 ≤ M n) (hMtop : Tendsto M atTop atTop)
    {m : ℕ → ℕ} (hmeq : IsEquivalent atTop (fun n ↦ (m n : ℝ)) M),
    IsEquivalent atTop
      (fun n ↦ b * (∑' k : ℕ, ((k + m n + 1 : ℕ) : ℝ) ^ (-q)) +
        (b / (M n) ^ (p + q)) * ∑ k ∈ Finset.range (m n), ((k : ℝ) + 1) ^ p)
      (fun n ↦ b * (1 / (q - 1) + 1 / (p + 1)) * (M n) ^ (1 - q)))

#check (@_root_.TsvdEstimation.optimalIndexWindow_isEquivalent_profile :
  ∀ {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    {m : ℕ → ℕ} (hwindow : ∀ᶠ n in atTop,
      m n = optimalIndex b c p q σ n ∨ m n + 1 = optimalIndex b c p q σ n),
    IsEquivalent atTop (fun n ↦ (m n : ℝ)) (optimalIndexProfile b c p q σ))

#check (@_root_.TsvdEstimation.optimalIndexProfile_noiseScale :
  ∀ {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hpq : 0 < p + q) (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n),
    b / (optimalIndexProfile b c p q σ n) ^ (p + q) = σ ^ 2 / ((n : ℝ) * c))

#check (@_root_.TsvdEstimation.optimalIndexProfile_errorScale :
  ∀ {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n),
    b * (1 / (q - 1) + 1 / (p + 1)) * (optimalIndexProfile b c p q σ n) ^ (1 - q) =
      optimalErrorConstant b c p q * (σ ^ 2 / (n : ℝ)) ^ ((q - 1) / (p + q)))

#check (@_root_.TsvdEstimation.scalarError_isEquivalent_of_optimalIndexWindow :
  ∀ {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    {m : ℕ → ℕ} (hwindow : ∀ᶠ n in atTop,
      m n = optimalIndex b c p q σ n ∨ m n + 1 = optimalIndex b c p q σ n),
    IsEquivalent atTop
      (fun n ↦ b * (∑' k : ℕ, ((k + m n + 1 : ℕ) : ℝ) ^ (-q)) +
        (σ ^ 2 / ((n : ℝ) * c)) * ∑ k ∈ Finset.range (m n), ((k : ℝ) + 1) ^ p)
      (fun n ↦ optimalErrorConstant b c p q * (σ ^ 2 / (n : ℝ)) ^ ((q - 1) / (p + q))))

/- vogel | Chap07.Theorem_7_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_16.AsymptoticError:
ReasBook revision af770e90ea20dc31b794cb6da9b2ccec9c34d929, equation (7.64). -/
#check (@_root_.TsvdEstimation.expectedSqErrorAlong_isEquivalent_of_optimalIndexWindow :
  ∀ {H F Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (hlen : ∀ n, (S n).length = ⊤) (f : H) {b c p q σ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hp : 1 < p) (hq : 1 < q) (hσ : 0 < σ)
    (η : ℕ → Ω → F) (R : ℕ → ℕ → F →L[ℝ] H)
    (hR : IsTsvdReconstructionFamily K S hlen R)
    (hLp : ∀ n, MeasureTheory.MemLp (η n) 2 μ)
    (hs : ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (hlen n) c p)
    (hf : ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (hlen n) f b q)
    {m : ℕ → ℕ}
    (hvar : ∀ᶠ n in atTop, ∀ i < m n, ∫ ω,
      (inner ℝ ((S n).leftBasis ((S n).natIndex (hlen n) i) : F) (η n ω)) ^ 2 ∂μ =
        σ ^ 2 / (n : ℝ))
    (hwindow : ∀ᶠ n in atTop,
      m n = optimalIndex b c p q σ n ∨ m n + 1 = optimalIndex b c p q σ n),
    IsEquivalent atTop (expectedSqErrorAlong μ K R f η m)
      (optimalErrorBenchmark K f b c p q σ))

end TsvdEstimation
