/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.InnerProductSpace.SingularSystem
public import ReasLib.Analysis.InverseProblems.SpectralFilter

/-!
# Singular-system filter series

A spectral filter weights each left singular coefficient of the datum by
`w (σ ^ 2) / σ` and uses it as a coefficient of the corresponding right singular vector.
A pointwise `HasSum` condition specifies when an operator realizes this series,
including the specialization to the Tikhonov filter.
-/

public section

noncomputable section

namespace ContinuousLinearMap.SingularSystem

universe u v

variable {H₁ : Type u} {H₂ : Type v}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- The singular-system filter series with scalar filter `w` applied to the
datum `g`. -/
@[expose]
def filterSeries
    (S : SingularSystem K) (w : ℝ → ℝ) (g : H₂) : S.Index → H₁ :=
  fun j ↦
    (((w (S.singularValue j ^ 2) / S.singularValue j) *
        inner ℝ (S.leftBasis j : H₂) g) •
      (S.rightBasis j : H₁))

/-- The filter summand at `j` is the right singular vector weighted by the
left singular coefficient of `g` and the filter factor
`w (S.singularValue j ^ 2) / S.singularValue j`. -/
@[simp] theorem filterSeries_apply
    (S : SingularSystem K) (w : ℝ → ℝ) (g : H₂) (j : S.Index) :
    S.filterSeries w g j =
      (((w (S.singularValue j ^ 2) / S.singularValue j) *
          inner ℝ (S.leftBasis j : H₂) g) •
        (S.rightBasis j : H₁)) :=
  rfl

/-- The reconstruction operator `R` is represented by the filter series of `S`
with scalar filter `w` when the series sums to `R g` for every datum `g`. -/
abbrev HasFilterRepresentation
    (S : SingularSystem K) (w : ℝ → ℝ) (R : H₂ →L[ℝ] H₁) : Prop :=
  ∀ g : H₂, HasSum (S.filterSeries w g) (R g)

/-- The filter representation holds exactly when the series for each datum `g`
sums to the reconstruction `R g`. -/
@[simp] theorem hasFilterRepresentation_iff
    (S : SingularSystem K) (w : ℝ → ℝ) (R : H₂ →L[ℝ] H₁) :
    S.HasFilterRepresentation w R ↔
      ∀ g : H₂, HasSum (S.filterSeries w g) (R g) :=
  Iff.rfl

/-- The reconstruction operator `R` has the Tikhonov filter-series
representation relative to `S` at parameter `α`. -/
abbrev HasTikhonovFilterRepresentation
    (S : SingularSystem K) (α : ℝ) (R : H₂ →L[ℝ] H₁) : Prop :=
  S.HasFilterRepresentation (SpectralFilter.tikhonov α) R

/-- The Tikhonov filter representation at `α` holds exactly when the series
with scalar filter `SpectralFilter.tikhonov α` sums to `R g` for every datum `g`. -/
@[simp] theorem hasTikhonovFilterRepresentation_iff
    (S : SingularSystem K) (α : ℝ) (R : H₂ →L[ℝ] H₁) :
    S.HasTikhonovFilterRepresentation α R ↔
      ∀ g : H₂,
        HasSum (S.filterSeries (SpectralFilter.tikhonov α) g) (R g) :=
  Iff.rfl

/-- Evaluate a filter-series representation on a specific datum. -/
theorem HasFilterRepresentation.hasSum
    {S : SingularSystem K} {w : ℝ → ℝ} {R : H₂ →L[ℝ] H₁}
    (hR : S.HasFilterRepresentation w R) (g : H₂) :
    HasSum (S.filterSeries w g) (R g) :=
  hR g

/-- Evaluate a Tikhonov filter-series representation on a specific datum. -/
theorem HasTikhonovFilterRepresentation.hasSum
    {S : SingularSystem K} {α : ℝ} {R : H₂ →L[ℝ] H₁}
    (hR : S.HasTikhonovFilterRepresentation α R) (g : H₂) :
    HasSum (S.filterSeries (SpectralFilter.tikhonov α) g) (R g) :=
  hR g

end ContinuousLinearMap.SingularSystem
