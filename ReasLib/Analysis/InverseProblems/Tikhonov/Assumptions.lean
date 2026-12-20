/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.DataModel
public import ReasLib.Analysis.InverseProblems.NullspaceConvergence
public import ReasLib.Analysis.InverseProblems.SingularValueDecay
public import ReasLib.Analysis.InverseProblems.SingularFourierDecay
public import ReasLib.Analysis.InverseProblems.FilterSeries
import ReasLib.Analysis.InnerProductSpace.SingularSystem.Expansion

/-!
# Standing assumptions for spectral Tikhonov regularization

For a sequence of inverse problems with infinite singular systems, the
assumptions combine an additive semistochastic data model, exact algebraic square
decay for singular values and target Fourier coefficients, and vanishing kernel
projections of the target. Each reconstruction is represented by the Tikhonov
filter series at its chosen parameter. The representation supplies a convergent
series for the reconstruction of each observed datum.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace FilterRegularization

universe u v

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- In the additive data model, the datum's left singular coefficient is the
singular value times the corresponding target coefficient plus the noise coefficient. -/
lemma inner_leftBasis_data_eq {K : H →L[ℝ] F}
    (S : ContinuousLinearMap.SingularSystem K) (fTrue : H) {d η : F}
    (h_data : HasSemistochasticDataModel K fTrue d η) (j : S.Index) :
    inner ℝ (S.leftBasis j : F) d =
      S.singularValue j * inner ℝ (S.rightBasis j : H) fTrue +
        inner ℝ (S.leftBasis j : F) η := by
  rw [(hasSemistochasticDataModel_iff K fTrue d η).mp h_data, inner_add_right,
    S.inner_leftBasis_map_eq fTrue j, RCLike.ofReal_real_eq_id, id_eq]

/-- A family of inverse problems with infinite singular systems satisfies these
standing assumptions when its data follow the semistochastic model, its singular
values and the generalized Fourier coefficients of `fTrue` have exact algebraic
square decay, the nullspace component of `fTrue` vanishes asymptotically, and the
reconstruction operators have the Tikhonov filter-series representation. -/
structure StandingAssumptions
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤) (fTrue : H)
    (c p b q : ℝ) (d η : ℕ → F)
    (R : ℕ → F →L[ℝ] H) (α : ℕ → ℝ) : Prop where
  /-- Each datum satisfies the additive semistochastic data model. -/
  semistochasticDataModel (n : ℕ) :
    HasSemistochasticDataModel (K n) fTrue (d n) (η n)
  /-- The singular values satisfy exact algebraic square decay at every positive index. -/
  singularValueSquareDecay (n : ℕ) :
    (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p
  /-- The generalized Fourier coefficients of `fTrue` have exact algebraic
  square decay along the right singular vectors. -/
  fourierCoefficientSquareDecay (n : ℕ) :
    (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q
  /-- The nullspace component of `fTrue` vanishes asymptotically. -/
  vanishingNullspaceComponent :
    HasVanishingNullspaceComponent K fTrue
  /-- The reconstruction operator has the Tikhonov filter representation at
  parameter `α n` relative to the singular system `S n`. -/
  filterRepresentation (n : ℕ) :
    (S n).HasTikhonovFilterRepresentation (α n) (R n)

namespace StandingAssumptions

@[expose] public section

set_option linter.defProp false in
/-- Build `StandingAssumptions` from its five defining assumption families. -/
def ofAssumptions
    {K : ℕ → H →L[ℝ] F}
    {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
    {h_length : ∀ n, (S n).length = ⊤} {fTrue : H}
    {c p b q : ℝ} {d η : ℕ → F}
    {R : ℕ → F →L[ℝ] H} {α : ℕ → ℝ}
    (h_dataModel : ∀ n, HasSemistochasticDataModel (K n) fTrue (d n) (η n))
    (h_singularValueSquareDecay :
      ∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p)
    (h_fourierCoefficientSquareDecay :
      ∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q)
    (h_vanishingNullspaceComponent : HasVanishingNullspaceComponent K fTrue)
    (h_filterRepresentation :
      ∀ n, (S n).HasTikhonovFilterRepresentation (α n) (R n)) : StandingAssumptions K S h_length fTrue c p b q d η R α :=
  { semistochasticDataModel := h_dataModel
    singularValueSquareDecay := h_singularValueSquareDecay
    fourierCoefficientSquareDecay := h_fourierCoefficientSquareDecay
    vanishingNullspaceComponent := h_vanishingNullspaceComponent
    filterRepresentation := h_filterRepresentation }

end

/-- Under `StandingAssumptions`, the datum `d n` is reconstructed by the
Tikhonov filter series attached to `S n` and `α n`. -/
theorem hasSum_apply_data
    {K : ℕ → H →L[ℝ] F}
    {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
    {h_length : ∀ n, (S n).length = ⊤} {fTrue : H}
    {c p b q : ℝ} {d η : ℕ → F}
    {R : ℕ → F →L[ℝ] H} {α : ℕ → ℝ}
    (h : StandingAssumptions K S h_length fTrue c p b q d η R α)
    (n : ℕ) :
    HasSum
      ((S n).filterSeries (SpectralFilter.tikhonov (α n)) (d n))
      (R n (d n)) :=
  (h.filterRepresentation n).hasSum (d n)

/-- The standing assumptions are equivalent to the conjunction of the data model,
the singular-value and Fourier-coefficient square-decay laws, convergence of the
nullspace component to zero, and the Tikhonov filter representation. -/
theorem iff
    {K : ℕ → H →L[ℝ] F}
    {S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n)}
    {h_length : ∀ n, (S n).length = ⊤} {fTrue : H}
    {c p b q : ℝ} {d η : ℕ → F}
    {R : ℕ → F →L[ℝ] H} {α : ℕ → ℝ} :
    StandingAssumptions K S h_length fTrue c p b q d η R α ↔
      (∀ n, HasSemistochasticDataModel (K n) fTrue (d n) (η n)) ∧
      (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) ∧
      (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) ∧
      HasVanishingNullspaceComponent K fTrue ∧
      ∀ n, (S n).HasTikhonovFilterRepresentation (α n) (R n) := by
  constructor
  · intro h
    exact ⟨h.semistochasticDataModel, h.singularValueSquareDecay,
      h.fourierCoefficientSquareDecay, h.vanishingNullspaceComponent,
      h.filterRepresentation⟩
  · rintro ⟨h_dataModel, h_singularValueSquareDecay, h_fourierCoefficientSquareDecay,
      h_vanishingNullspaceComponent, h_filterRepresentation⟩
    exact StandingAssumptions.ofAssumptions
      h_dataModel h_singularValueSquareDecay
      h_fourierCoefficientSquareDecay h_vanishingNullspaceComponent h_filterRepresentation

end StandingAssumptions

end FilterRegularization
