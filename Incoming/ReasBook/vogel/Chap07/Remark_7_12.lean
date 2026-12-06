/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.Assumptions
public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.NoiseAmplification

/-!
Remark 7.12 (summary of standing Chapter 7 assumptions).

This source item is a prose recap of five recurring assumptions in the Chapter 7
analysis:

* the semidiscrete semistochastic data model `(7.34)`,
* singular-system data for `K n` together with the algebraic square decay
  `(7.49)`,
* algebraic square decay of the generalized Fourier coefficients of `fTrue`
  from `(7.53)`,
* vanishing nullspace component as `n → ∞`,
* and the linear filtering representation `(7.36)` for the Tikhonov solution.

ReasLib's `DataModel` module owns the additive data equation.
The `Tikhonov.Assumptions` module bundles the five laws using the
nullspace convergence, singular-value decay, Fourier-coefficient decay,
and filter-series APIs.
-/

namespace FilterRegularization

universe u v

/- The semidiscrete semistochastic data model `(7.34)` is the noisy data
equation `d = K fTrue + η`. -/
#check (@_root_.FilterRegularization.HasSemistochasticDataModel :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    (K : H →L[ℝ] F) → (fTrue : H) → (d η : F) → Prop)

#check (@_root_.FilterRegularization.hasSemistochasticDataModel_iff :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : H →L[ℝ] F) (fTrue : H) (d η : F),
    HasSemistochasticDataModel K fTrue d η ↔ d = K fTrue + η)

#check (@_root_.FilterRegularization.StandingAssumptions :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)),
    (∀ n, (S n).length = ⊤) → H → ℝ → ℝ → ℝ → ℝ →
    (ℕ → F) → (ℕ → F) → (ℕ → F →L[ℝ] H) → (ℕ → ℝ) → Prop)

#check (@_root_.FilterRegularization.StandingAssumptions.ofAssumptions :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : ℕ → H →L[ℝ] F}
    {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
    {h_length : ∀ n, (S n).length = ⊤} {fTrue : H}
    {c p b q : ℝ} {d η : ℕ → F}
    {R : ℕ → F →L[ℝ] H} {α : ℕ → ℝ},
    (∀ n, HasSemistochasticDataModel (K n) fTrue (d n) (η n)) →
    (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
    (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
    HasVanishingNullspaceComponent K fTrue →
    (∀ n, (S n).HasTikhonovFilterRepresentation (α n) (R n)) →
    StandingAssumptions K S h_length fTrue c p b q d η R α)

#check (@_root_.FilterRegularization.StandingAssumptions.hasSum_apply_data :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : ℕ → H →L[ℝ] F}
    {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
    {h_length : ∀ n, (S n).length = ⊤} {fTrue : H}
    {c p b q : ℝ} {d η : ℕ → F}
    {R : ℕ → F →L[ℝ] H} {α : ℕ → ℝ},
    StandingAssumptions K S h_length fTrue c p b q d η R α →
    ∀ n : ℕ, HasSum ((S n).filterSeries (SpectralFilter.tikhonov (α n)) (d n)) (R n (d n)))

/- vogel | Chap07.Remark_7_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_12
The standing assumptions are equivalent to the conjunction of the five Chapter 7 laws. -/
#check (@_root_.FilterRegularization.StandingAssumptions.iff :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : ℕ → H →L[ℝ] F}
    {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
    {h_length : ∀ n, (S n).length = ⊤} {fTrue : H}
    {c p b q : ℝ} {d η : ℕ → F}
    {R : ℕ → F →L[ℝ] H} {α : ℕ → ℝ},
    StandingAssumptions K S h_length fTrue c p b q d η R α ↔
      (∀ n, HasSemistochasticDataModel (K n) fTrue (d n) (η n)) ∧
      (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) ∧
      (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) ∧
      HasVanishingNullspaceComponent K fTrue ∧
      (∀ n, (S n).HasTikhonovFilterRepresentation (α n) (R n)))

end FilterRegularization
