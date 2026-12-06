/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.MatchedSource

/-!
# A finite spectral model for Theorem 7.29

The effective parameter of the book's discrete filter is `τ = N * α`.
For a matched source, whose squared solution coefficients all equal `σ² / κ`,
the expected GCV score and the actual predictive risk have the same minimizer
`τ = κ`.  These finite sum statements require no quadrature approximation.
Two distinct eigenvalues are necessary for GCV uniqueness: for a scalar
influence matrix GCV is constant in the parameter. Predictive-risk uniqueness requires
at least one positive eigenvalue.

The finite spectral formulas factor as the normalized scores times `N * σ² / κ`
for expected GCV and `σ² / N` for predictive risk. The factors are nonnegative
and are positive for `σ ≠ 0` when the spectrum is nonempty and `κ > 0`.
-/

open scoped BigOperators

open TikhonovGcv

/- vogel | Chap07.Theorem_7_29 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_29.MatchedSource -/
#check (_root_.TikhonovGcv.MatchedSource.gcvScore_min :
    ∀ {ι : Type*} [Fintype ι]
    (κ : ℝ) (eig : ι → ℝ) (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i)
    [Nonempty ι] {τ : ℝ} (_ : 0 < τ),
    MatchedSource.gcvScore κ eig κ ≤ MatchedSource.gcvScore κ eig τ)

#check (_root_.TikhonovGcv.MatchedSource.gcvScore :
    ∀ {ι : Type*} [Fintype ι], ℝ → (ι → ℝ) → ℝ → ℝ)

#check (_root_.TikhonovGcv.MatchedSource.predictiveScore :
    ∀ {ι : Type*} [Fintype ι], ℝ → (ι → ℝ) → ℝ → ℝ)

#check (_root_.TikhonovGcv.MatchedSource.gcvScore_at_match :
    ∀ {ι : Type*} [Fintype ι]
    (κ : ℝ) (eig : ι → ℝ) (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i)
    [Nonempty ι],
    MatchedSource.gcvScore κ eig κ = 1 / (∑ i, 1 / (κ + eig i)))

#check (_root_.TikhonovGcv.MatchedSource.gcvScore_eq_min_iff :
    ∀ {ι : Type*} [Fintype ι]
    (κ : ℝ) (eig : ι → ℝ) (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i)
    (_ : ∃ i j, eig i ≠ eig j) {τ : ℝ} (_ : 0 < τ),
    MatchedSource.gcvScore κ eig τ = MatchedSource.gcvScore κ eig κ ↔ τ = κ)

#check (_root_.TikhonovGcv.MatchedSource.predictiveScore_min :
    ∀ {ι : Type*} [Fintype ι]
    (κ : ℝ) (eig : ι → ℝ) (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i)
    {τ : ℝ} (_ : 0 < τ),
    MatchedSource.predictiveScore κ eig κ ≤ MatchedSource.predictiveScore κ eig τ)

#check (_root_.TikhonovGcv.MatchedSource.predictiveScore_eq_min_iff :
    ∀ {ι : Type*} [Fintype ι]
    (κ : ℝ) (eig : ι → ℝ) (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i)
    (_ : ∃ i, 0 < eig i) {τ : ℝ} (_ : 0 < τ),
    MatchedSource.predictiveScore κ eig τ = MatchedSource.predictiveScore κ eig κ ↔ τ = κ)

#check (_root_.TikhonovGcv.MatchedSource.spectralGcv_eq :
    ∀ {ι : Type*} [Fintype ι]
    [Nonempty ι] (κ σ : ℝ) (eig : ι → ℝ)
    (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i) {τ : ℝ} (_ : 0 < τ),
    (((1 / (Fintype.card ι : ℝ)) *
        ∑ i, (eig i / (eig i + τ) - 1) ^ 2 * eig i * (σ ^ 2 / κ) +
      (σ ^ 2 / (Fintype.card ι : ℝ)) *
        ∑ i, (eig i / (eig i + τ) - 1) ^ 2) /
      ((((Fintype.card ι : ℝ) - ∑ i, eig i / (eig i + τ)) /
        (Fintype.card ι : ℝ)) ^ 2)) =
      ((Fintype.card ι : ℝ) * σ ^ 2 / κ) * MatchedSource.gcvScore κ eig τ)

#check (_root_.TikhonovGcv.MatchedSource.spectralPredictive_eq :
    ∀ {ι : Type*} [Fintype ι]
    (κ σ : ℝ) (eig : ι → ℝ)
    (_ : 0 < κ) (_ : ∀ i, 0 ≤ eig i) {τ : ℝ} (_ : 0 < τ),
    (1 / (Fintype.card ι : ℝ)) *
        (∑ i, (eig i / (eig i + τ) - 1) ^ 2 * eig i * (σ ^ 2 / κ)) +
      (σ ^ 2 / (Fintype.card ι : ℝ)) *
        (∑ i, (eig i / (eig i + τ)) ^ 2) =
      (σ ^ 2 / (Fintype.card ι : ℝ)) * MatchedSource.predictiveScore κ eig τ)
