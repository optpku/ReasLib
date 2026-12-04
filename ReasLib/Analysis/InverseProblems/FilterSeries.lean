/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import ReasLib.Analysis.Normed.Operator.BoundedLinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.InnerProductSpace.SingularSystem
public import ReasLib.Analysis.InverseProblems.SpectralFilter

/-!
# Singular-system filter series

A spectral filter weights each left singular coefficient of the datum by
`w (σ ^ 2) / σ` and uses it as a coefficient of the corresponding right singular vector.
A pointwise `HasSum` condition specifies when an operator realizes this series,
including the specialization to the Tikhonov filter.

A uniform bound on the scalar weights gives a bounded diagonal map on square-summable
coefficients and hence a continuous linear reconstruction operator. Applying this
construction at each parameter yields a reconstruction family.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapters 2 and 7.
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

private theorem exists_hasFilterRepresentation
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    ∃ T : H₂ →L[ℝ] H₁, S.HasFilterRepresentation w T := by
  rcases h_bound with ⟨C, hC0, hC⟩
  have hmul :
      ∀ j : S.Index,
        ‖ContinuousLinearMap.mul ℝ ℝ (w (S.singularValue j ^ 2) / S.singularValue j)‖ ≤ C := by
    intro j
    rw [ContinuousLinearMap.opNorm_mul_apply]
    simpa [Real.norm_eq_abs, abs_div] using hC (S.singularValue j) (S.singularValue_pos j)
  let D : lp (fun _ : S.Index ↦ ℝ) 2 →L[ℝ] lp (fun _ : S.Index ↦ ℝ) 2 :=
    lp.mapCLM 2
      (fun j => ContinuousLinearMap.mul ℝ ℝ (w (S.singularValue j ^ 2) / S.singularValue j))
      hC0
      hmul
  let L :
      H₂ →L[ℝ] lp (fun _ : S.Index ↦ ℝ) 2 :=
    (↑S.leftBasis.repr.toContinuousLinearEquiv :
      K.range.topologicalClosure →L[ℝ] lp (fun _ : S.Index ↦ ℝ) 2) ∘L
      K.range.topologicalClosure.orthogonalProjectionOnto
  let R :
      lp (fun _ : S.Index ↦ ℝ) 2 →L[ℝ] H₁ :=
    K.kerᗮ.subtypeL ∘L
      (↑S.rightBasis.repr.symm.toContinuousLinearEquiv :
        lp (fun _ : S.Index ↦ ℝ) 2 →L[ℝ] K.kerᗮ)
  let T : H₂ →L[ℝ] H₁ := R ∘L (D ∘L L)
  have hsumT : ∀ g : H₂, HasSum (S.filterSeries w g) (T g) := by
    intro g
    have hsumSubtype :
        HasSum
          (fun j : S.Index ↦
            (D (S.leftBasis.repr (K.range.topologicalClosure.orthogonalProjectionOnto g)) j) •
              (S.rightBasis j : K.kerᗮ))
          (S.rightBasis.repr.symm
            (D (S.leftBasis.repr (K.range.topologicalClosure.orthogonalProjectionOnto g)))) := by
      simpa using
        S.rightBasis.hasSum_repr_symm
          (D (S.leftBasis.repr (K.range.topologicalClosure.orthogonalProjectionOnto g)))
    have hsumH1 := hsumSubtype.mapL K.kerᗮ.subtypeL
    refine HasSum.congr_fun (by simpa [T, R, L] using hsumH1) ?_
    intro j
    have hcoeff :
        S.leftBasis.repr (K.range.topologicalClosure.orthogonalProjectionOnto g) j =
          inner ℝ (S.leftBasis j : H₂) g := by
      rw [HilbertBasis.repr_apply_apply]
      exact K.range.topologicalClosure.inner_orthogonalProjectionOnto_eq_of_mem_left
        (S.leftBasis j) g
    rw [S.filterSeries_apply]
    simp [D, hcoeff]
  exact ⟨T, hsumT⟩

/-- The singular-system reconstruction series defines a bounded linear map from `H₂` to `H₁`
when the filter factor `w (s ^ 2) / s` is uniformly bounded over positive `s`. -/
theorem isBoundedLinearMap_tsum_filterSeries
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    IsBoundedLinearMap ℝ (fun g : H₂ ↦ ∑' j, S.filterSeries w g j) := by
  obtain ⟨T, hT⟩ := exists_hasFilterRepresentation S w h_bound
  have htsum : (fun g : H₂ ↦ ∑' j, S.filterSeries w g j) = T := by
    funext g
    exact (hT.hasSum g).tsum_eq
  exact htsum.symm ▸ T.isBoundedLinearMap

/-- Under a uniform bound on the filter factor, the reconstruction series is additive in the datum. -/
theorem map_add_tsum_filterSeries
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    ∀ g h : H₂,
      (∑' j, S.filterSeries w (g + h) j) =
        (∑' j, S.filterSeries w g j) + (∑' j, S.filterSeries w h j) := by
  intro g h
  let T : H₂ →L[ℝ] H₁ :=
    (isBoundedLinearMap_tsum_filterSeries S w h_bound).toContinuousLinearMap
  -- Compare the three series through the continuous linear map bundled from the owner witness.
  change T (g + h) = T g + T h
  exact T.map_add g h

/-- Under a uniform bound on the filter factor, the reconstruction series is homogeneous under real
scalar multiplication of the datum. -/
theorem map_smul_tsum_filterSeries
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    ∀ (c : ℝ) (g : H₂),
      (∑' j, S.filterSeries w (c • g) j) =
        c • (∑' j, S.filterSeries w g j) := by
  intro c g
  let T : H₂ →L[ℝ] H₁ :=
    (isBoundedLinearMap_tsum_filterSeries S w h_bound).toContinuousLinearMap
  -- Compare the two series through the continuous linear map bundled from the owner witness.
  change T (c • g) = c • T g
  exact T.map_smulₛₗ c g

/-- Under a uniform bound on the filter factor, the reconstruction series defines a continuous map
from `H₂` to `H₁`. -/
theorem continuous_tsum_filterSeries
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    Continuous (fun g : H₂ ↦ ∑' j, S.filterSeries w g j) := by
  -- Continuity is inherited from the bounded-linearity owner.
  exact (isBoundedLinearMap_tsum_filterSeries S w h_bound).continuous

/-- Bundle the singular-system filter series as a continuous linear map from `H₂` to `H₁`
when the filter factor is uniformly bounded. -/
def reconstructionOperator
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    H₂ →L[ℝ] H₁ :=
  (isBoundedLinearMap_tsum_filterSeries S w h_bound).toContinuousLinearMap

/-- The reconstruction operators for a parameterized scalar filter, with a uniform bound on
the filter factor at each parameter. -/
@[expose]
def reconstructionFamily {ι : Type*}
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C) :
    ι → H₂ →L[ℝ] H₁ :=
  fun α ↦ S.reconstructionOperator (w α) (h_bound α)

/-- Evaluating `S.reconstructionOperator w h_bound` gives the `tsum` of the filter series. -/
theorem reconstructionOperator_apply
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) (g : H₂) :
    S.reconstructionOperator w h_bound g = ∑' j, S.filterSeries w g j := by
  -- Evaluate the continuous linear map bundled from the bounded-linearity witness.
  rw [reconstructionOperator]
  exact IsBoundedLinearMap.toContinuousLinearMap_apply
    (hf := isBoundedLinearMap_tsum_filterSeries S w h_bound)
    g

/-- Evaluating the reconstruction family at `α` recovers the corresponding reconstruction
operator. -/
@[simp] theorem reconstructionFamily_apply {ι : Type*}
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C) (α : ι) :
    S.reconstructionFamily w h_bound α = S.reconstructionOperator (w α) (h_bound α) := rfl

/-- For every datum, the singular-system filter series sums to the value of the reconstruction
operator obtained from the uniformly bounded filter factor. -/
theorem hasFilterRepresentation_reconstructionOperator
    (S : SingularSystem K) (w : ℝ → ℝ)
    (h_bound : ∃ C ≥ 0, ∀ s > 0, |w (s ^ 2) / s| ≤ C) :
    S.HasFilterRepresentation w (S.reconstructionOperator w h_bound) := by
  obtain ⟨T, hT⟩ := exists_hasFilterRepresentation S w h_bound
  intro g
  rw [reconstructionOperator_apply, (hT.hasSum g).tsum_eq]
  exact hT.hasSum g

end ContinuousLinearMap.SingularSystem
