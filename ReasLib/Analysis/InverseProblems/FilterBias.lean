/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.SingularSystem.Truncation
public import ReasLib.Analysis.InverseProblems.FilterSeries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Bias estimates for spectral filters

On exact range data, the reconstruction error is the inverse expansion weighted by
the filter bias. Uniform and finite-support bounds on those multipliers control the error.
-/

public section

noncomputable section

open Filter
open scoped Topology BigOperators ENNReal

namespace ContinuousLinearMap.SingularSystem

universe u v w

variable {H₁ : Type u} {H₂ : Type v} {ι : Type w}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {K : H₁ →L[ℝ] H₂}

/-- The exact-data reconstruction error is the right-basis expansion
obtained by multiplying the pseudoinverse coordinates by the bias multipliers. -/
theorem hasSum_exactDataError
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) :
    HasSum
      (fun j : S.Index ↦
        (((w α (S.singularValue j ^ 2) - 1) *
            S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j) •
          (S.rightBasis j : H₁)))
      (S.reconstructionFamily w h_bound α (g : H₂) -
        (K.kerOrthogonalEquivRange.symm g : H₁)) := by
  have hrec :
      HasSum
        (fun j : S.Index ↦
          (((w α (S.singularValue j ^ 2) / S.singularValue j) *
              inner ℝ (S.leftBasis j : H₂) (g : H₂)) •
            (S.rightBasis j : H₁)))
        (S.reconstructionFamily w h_bound α (g : H₂)) := by
    -- Rewrite the reconstruction family using its filter-series formula.
    change HasSum (S.filterSeries (w α) (g : H₂))
      (S.reconstructionFamily w h_bound α (g : H₂))
    simpa [reconstructionFamily_apply] using
      (S.hasFilterRepresentation_reconstructionOperator (w α) (h_bound α)).hasSum (g : H₂)
  have hpinv : HasSum
      (fun j : S.Index ↦
        (inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j) •
          (S.rightBasis j : H₁))
      (K.kerOrthogonalEquivRange.symm g : H₁) := S.hasSum_rangeInverse g
  have hsub := hrec.sub hpinv
  refine HasSum.congr_fun hsub ?_
  intro j
  have hrepr : S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j =
      inner ℝ (S.leftBasis j : H₂) (g : H₂) / S.singularValue j :=
    S.rangeInverse_repr g j
  rw [hrepr]
  have hs_ne : S.singularValue j ≠ 0 := ne_of_gt (S.singularValue_pos j)
  rw [← sub_smul]
  congr 1
  -- Clear the single denominator to identify the bias multiplier.
  field_simp [hs_ne]

/-- A uniform bound on the bias multipliers controls the exact-data
reconstruction error by the norm of `(K.kerOrthogonalEquivRange.symm g : H₁)`. -/
theorem norm_exactDataError_le
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j : S.Index, |w α (S.singularValue j ^ 2) - 1| ≤ B) :
    ‖S.reconstructionFamily w h_bound α (g : H₂) -
        (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
      B * ‖(K.kerOrthogonalEquivRange.symm g : H₁)‖ := by
  let pinv : H₁ := (K.kerOrthogonalEquivRange.symm g : H₁)
  change ‖S.reconstructionFamily w h_bound α (g : H₂) - pinv‖ ≤ B * ‖pinv‖
  let c : lp (fun _ : S.Index ↦ ℝ) 2 :=
    S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g)
  have hmul :
      ∀ j : S.Index,
        ‖ContinuousLinearMap.mul ℝ ℝ (w α (S.singularValue j ^ 2) - 1)‖ ≤ B := by
    intro j
    rw [ContinuousLinearMap.opNorm_mul_apply]
    simpa [Real.norm_eq_abs] using hB j
  let D : lp (fun _ : S.Index ↦ ℝ) 2 →L[ℝ] lp (fun _ : S.Index ↦ ℝ) 2 :=
    lp.mapCLM 2
      (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (w α (S.singularValue j ^ 2) - 1))
      hB0
      hmul
  let e := S.rightBasis.repr
  let y : K.kerᗮ := e.symm (D c)
  have hdiagSubtype :
      HasSum
        (fun j : S.Index ↦
          (D c j) • (S.rightBasis j : K.kerᗮ))
        y := by
    -- Expand the diagonal multiplier output in the right Hilbert basis.
    simpa [c, e, y] using S.rightBasis.hasSum_repr_symm (D c)
  have hdiag :
      HasSum
        (fun j : S.Index ↦
          (((w α (S.singularValue j ^ 2) - 1) *
              S.rightBasis.repr (K.kerOrthogonalEquivRange.symm g) j) •
            (S.rightBasis j : H₁)))
        ((y : K.kerᗮ) : H₁) := by
    -- Forget the subtype codomain and unfold the diagonal multiplier coordinatewise.
    refine HasSum.congr_fun (by simpa [D, c] using hdiagSubtype.mapL K.kerᗮ.subtypeL) ?_
    intro j
    apply congrArg (fun a : ℝ ↦ a • (S.rightBasis j : H₁))
    ring
  have herr :
      S.reconstructionFamily w h_bound α (g : H₂) - pinv =
        ((y : K.kerᗮ) : H₁) := by
    -- The exact-data error is the same right-basis series as the diagonal multiplier output.
    exact (hasSum_exactDataError S w h_bound g α).unique hdiag
  have hDnorm : ‖D‖ ≤ B := by
    -- The diagonal operator inherits the uniform multiplier bound.
    exact lp.norm_mapCLM_le 2
      (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (w α (S.singularValue j ^ 2) - 1))
      hB0
      hmul
  have hc :
      ‖c‖ = ‖pinv‖ := by
    -- `c` is the right-basis coefficient vector of the range pseudoinverse.
    calc
      ‖c‖ = ‖K.kerOrthogonalEquivRange.symm g‖ := by
        simp [c]
      _ = ‖pinv‖ := by
        rfl
  calc
    ‖S.reconstructionFamily w h_bound α (g : H₂) - pinv‖ =
        ‖((y : K.kerᗮ) : H₁)‖ := by
          rw [herr]
    _ = ‖y‖ := by
          rfl
    _ = ‖D c‖ := by
          simp [y]
    _ ≤ ‖D‖ * ‖c‖ := by
          exact D.le_opNorm c
    _ ≤ B * ‖c‖ := by
          exact mul_le_mul_of_nonneg_right hDnorm (norm_nonneg c)
    _ = B * ‖pinv‖ := by
          rw [hc]

/-- A finite right-basis head only depends on the filter bias on its
own support. -/
theorem norm_finiteSupportError_le_sum
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (F : Finset S.Index) (xF : K.kerᗮ)
    (hsupport : ∀ j : S.Index, j ∉ F → S.rightBasis.repr xF j = 0)
    (B : ℝ)
    (hB : ∀ j ∈ F, |w α (S.singularValue j ^ 2) - 1| ≤ B) :
    ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖ ≤
      B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) := by
  let gF : K.range := ⟨K (xF : H₁), by exact ⟨(xF : H₁), rfl⟩⟩
  let e : S.Index → H₁ := fun j ↦
    (((w α (S.singularValue j ^ 2) - 1) * S.rightBasis.repr xF j) •
      (S.rightBasis j : H₁))
  have hsymm :
      K.kerOrthogonalEquivRange.symm gF = xF := by
    -- The inverse image of the range point `K xF` is exactly the chosen `K.kerᗮ` head.
    have hx :
        K.kerOrthogonalEquivRange xF = gF := by
      ext
      simp [gF, ContinuousLinearMap.kerOrthogonalEquivRange_apply]
    rw [← hx]
    exact K.kerOrthogonalEquivRange.symm_apply_apply xF
  have herrSeries :
      HasSum e (S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)) := by
    -- Rewrite the exact-data error for the range datum `K xF`.
    simpa [e, gF, hsymm] using
      hasSum_exactDataError S w h_bound gF α
  have hsumFinite : HasSum e (Finset.sum F e) := by
    -- The error series is finite because the right-basis coordinates vanish off `F`.
    refine hasSum_sum_of_ne_finset_zero ?_
    intro j hj
    simp [e, hsupport j hj]
  have herr :
      S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁) =
        Finset.sum F e := by
    -- Identify the exact-data error with the finite supported sum.
    exact herrSeries.unique hsumFinite
  calc
    ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖ = ‖Finset.sum F e‖ := by
      rw [herr]
    _ ≤ Finset.sum F fun j ↦ ‖e j‖ := norm_sum_le _ _
    _ = Finset.sum F fun j ↦ |w α (S.singularValue j ^ 2) - 1| * |S.rightBasis.repr xF j| := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have horth := S.rightBasis.orthonormal
      have hbasis : ‖(S.rightBasis j : H₁)‖ = 1 := by
        simpa using horth.norm_eq_one j
      calc
        ‖((w α (S.singularValue j ^ 2) - 1) * S.rightBasis.repr xF j) •
            (S.rightBasis j : H₁)‖ =
            |(w α (S.singularValue j ^ 2) - 1) * S.rightBasis.repr xF j| *
              ‖(S.rightBasis j : H₁)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
        _ = |w α (S.singularValue j ^ 2) - 1| * |S.rightBasis.repr xF j| * 1 := by
              rw [abs_mul, hbasis]
        _ = |w α (S.singularValue j ^ 2) - 1| * |S.rightBasis.repr xF j| := by ring
    _ ≤ Finset.sum F fun j ↦ B * |S.rightBasis.repr xF j| := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact mul_le_mul_of_nonneg_right (hB j hj) (abs_nonneg _)
    _ = B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) := by
      rw [Finset.mul_sum]

/-- A finite right-basis head is controlled in norm by the largest bias
multiplier on its support. -/
theorem norm_finiteSupportError_le
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (F : Finset S.Index) (xF : K.kerᗮ)
    (hsupport : ∀ j : S.Index, j ∉ F → S.rightBasis.repr xF j = 0)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j ∈ F, |w α (S.singularValue j ^ 2) - 1| ≤ B) :
    ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖ ≤
      B * ‖(xF : H₁)‖ := by
  let gF : K.range := ⟨K (xF : H₁), by exact ⟨(xF : H₁), rfl⟩⟩
  let c : lp (fun _ : S.Index ↦ ℝ) 2 := S.rightBasis.repr xF
  let m : S.Index → ℝ := fun j ↦ if j ∈ F then w α (S.singularValue j ^ 2) - 1 else 0
  have hmul :
      ∀ j : S.Index, ‖ContinuousLinearMap.mul ℝ ℝ (m j)‖ ≤ B := by
    intro j
    rw [ContinuousLinearMap.opNorm_mul_apply]
    by_cases hj : j ∈ F
    · -- On the chosen support, the multiplier is bounded by the prescribed bias budget.
      simpa [m, hj, Real.norm_eq_abs] using hB j hj
    · -- Off the support, the auxiliary multiplier vanishes.
      simp [m, hj, hB0]
  let D : lp (fun _ : S.Index ↦ ℝ) 2 →L[ℝ] lp (fun _ : S.Index ↦ ℝ) 2 :=
    lp.mapCLM 2 (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (m j)) hB0 hmul
  let e := S.rightBasis.repr
  let y : K.kerᗮ := e.symm (D c)
  have hdiagSubtype :
      HasSum
        (fun j : S.Index ↦
          (D c j) • (S.rightBasis j : K.kerᗮ))
        y := by
    -- Expand the diagonal output in the right Hilbert basis.
    simpa [c, e, y] using S.rightBasis.hasSum_repr_symm (D c)
  have hdiag :
      HasSum
        (fun j : S.Index ↦
          (((w α (S.singularValue j ^ 2) - 1) * S.rightBasis.repr xF j) •
            (S.rightBasis j : H₁)))
        ((y : K.kerᗮ) : H₁) := by
    -- Encode the finite-support bias multiplier as a bounded diagonal map on
    -- `lp 2`, so the head estimate depends on `‖xF‖` rather than an `l1` support sum.
    refine HasSum.congr_fun (by simpa [D, c] using hdiagSubtype.mapL K.kerᗮ.subtypeL) ?_
    intro j
    have hm :
        m j * S.rightBasis.repr xF j =
          (w α (S.singularValue j ^ 2) - 1) * S.rightBasis.repr xF j := by
      by_cases hj : j ∈ F
      · simp [m, hj]
      · simp [m, hj, hsupport j hj]
    -- Rewrite the diagonal coefficient to the actual bias multiplier on `xF`.
    simpa using congrArg (fun a : ℝ ↦ a • (S.rightBasis j : H₁)) hm.symm
  have hsymm :
      K.kerOrthogonalEquivRange.symm gF = xF := by
    -- The inverse image of the range datum `K xF` is the chosen head itself.
    have hx :
        K.kerOrthogonalEquivRange xF = gF := by
      ext
      simp [gF, ContinuousLinearMap.kerOrthogonalEquivRange_apply]
    rw [← hx]
    exact K.kerOrthogonalEquivRange.symm_apply_apply xF
  have hdiagRange :
      HasSum
        (fun j : S.Index ↦
          (((w α (S.singularValue j ^ 2) - 1) *
              S.rightBasis.repr (K.kerOrthogonalEquivRange.symm gF) j) •
            (S.rightBasis j : H₁)))
        ((y : K.kerᗮ) : H₁) := by
    -- Identify the supported head with the canonical inverse image of `gF`.
    simpa [hsymm] using hdiag
  have herr :
      S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁) =
        ((y : K.kerᗮ) : H₁) := by
    -- The exact-data error equals the diagonal multiplier output on the supported head.
    simpa [gF, hsymm] using
      (hasSum_exactDataError S w h_bound gF α).unique hdiagRange
  have hDnorm : ‖D‖ ≤ B := by
    -- The auxiliary diagonal map inherits the supportwise bias bound.
    exact lp.norm_mapCLM_le 2 (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (m j)) hB0 hmul
  have hc :
      ‖c‖ = ‖(xF : H₁)‖ := by
    -- `c` is the right-basis coordinate vector of `xF`.
    calc
      ‖c‖ = ‖xF‖ := by
        simp [c]
      _ = ‖(xF : H₁)‖ := by
        rfl
  calc
    ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖ =
        ‖((y : K.kerᗮ) : H₁)‖ := by
          rw [herr]
    _ = ‖y‖ := by
          rfl
    _ = ‖D c‖ := by
          simp [y]
    _ ≤ ‖D‖ * ‖c‖ := by
          exact D.le_opNorm c
    _ ≤ B * ‖c‖ := by
          exact mul_le_mul_of_nonneg_right hDnorm (norm_nonneg c)
    _ = B * ‖(xF : H₁)‖ := by
          rw [hc]

/-- Split the exact-data reconstruction error against a finite
right-basis head and bound the three resulting pieces separately. -/
theorem norm_exactDataError_le_of_finiteSupport
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) (F : Finset S.Index) (xF : K.kerᗮ)
    (hsupport : ∀ j : S.Index, j ∉ F → S.rightBasis.repr xF j = 0)
    (B : ℝ) (_hB0 : 0 ≤ B)
    (hB : ∀ j ∈ F, |w α (S.singularValue j ^ 2) - 1| ≤ B) :
    ‖S.reconstructionFamily w h_bound α (g : H₂) -
        (K.kerOrthogonalEquivRange.symm g : H₁)‖ ≤
      ‖S.reconstructionFamily w h_bound α‖ * ‖(g : H₂) - K (xF : H₁)‖ +
        B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) +
          ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ := by
  let Rα := S.reconstructionFamily w h_bound α
  let pinv : H₁ := (K.kerOrthogonalEquivRange.symm g : H₁)
  have hsplit :
      Rα (g : H₂) - pinv =
        (Rα (g : H₂) - Rα (K (xF : H₁))) +
          ((Rα (K (xF : H₁)) - (xF : H₁)) + ((xF : H₁) - pinv)) := by
    -- Split the reconstruction error into transport, finite-head, and approximation terms.
    simp [Rα, pinv, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have htail :
      ‖Rα (g : H₂) - Rα (K (xF : H₁))‖ ≤
        ‖Rα‖ * ‖(g : H₂) - K (xF : H₁)‖ := by
    -- The transport term is controlled by the operator norm of the chosen reconstruction map.
    simpa only [dist_eq_norm, Rα] using
      (S.reconstructionFamily w h_bound α).dist_le_opNorm (g : H₂) (K (xF : H₁))
  have hhead :
      ‖Rα (K (xF : H₁)) - (xF : H₁)‖ ≤
        B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) := by
    -- The finite-head exact-data error only depends on the bias on the active support.
    simpa [Rα] using
      norm_finiteSupportError_le_sum
        S w h_bound α F xF hsupport B hB
  have happrox :
      ‖(xF : H₁) - pinv‖ = ‖pinv - (xF : H₁)‖ := by
    -- Rewrite the approximation term to match the target orientation.
    rw [norm_sub_rev]
  calc
    ‖S.reconstructionFamily w h_bound α (g : H₂) - pinv‖ = ‖Rα (g : H₂) - pinv‖ := by
      rfl
    _ = ‖(Rα (g : H₂) - Rα (K (xF : H₁))) +
          ((Rα (K (xF : H₁)) - (xF : H₁)) + ((xF : H₁) - pinv))‖ := by
      rw [hsplit]
    _ ≤ ‖Rα (g : H₂) - Rα (K (xF : H₁))‖ +
          ‖(Rα (K (xF : H₁)) - (xF : H₁)) + ((xF : H₁) - pinv)‖ := by
      exact norm_add_le _ _
    _ ≤ ‖Rα (g : H₂) - Rα (K (xF : H₁))‖ +
          (‖Rα (K (xF : H₁)) - (xF : H₁)‖ + ‖(xF : H₁) - pinv‖) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖Rα‖ * ‖(g : H₂) - K (xF : H₁)‖ +
          (B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) + ‖(xF : H₁) - pinv‖) := by
      exact add_le_add htail (add_le_add hhead le_rfl)
    _ = ‖Rα‖ * ‖(g : H₂) - K (xF : H₁)‖ +
          B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) +
            ‖pinv - (xF : H₁)‖ := by
      rw [happrox]
      ring

/-- Once a finite head already meets the approximation, transport, and
supportwise bias budgets at one stage, the three stagewise exact-data inequalities follow
immediately. -/
private theorem exactDataStageFromFiniteHeadBudget
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) {δ ηApprox ηTail ηHead : ℝ}
    (F : Finset S.Index) (xF : K.kerᗮ)
    (hsupport : ∀ j : S.Index, j ∉ F → S.rightBasis.repr xF j = 0)
    (B : ℝ)
    (happrox :
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ ≤ ηApprox)
    (hdata : ‖(g : H₂) - K (xF : H₁)‖ ≤ δ)
    (hB : ∀ j ∈ F, |w α (S.singularValue j ^ 2) - 1| ≤ B)
    (hheadBudget :
      B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) ≤ ηHead)
    (hnorm :
      ‖S.reconstructionFamily w h_bound α‖ * δ ≤ ηTail) :
    ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ ≤ ηApprox ∧
      ‖S.reconstructionFamily w h_bound α (g : H₂) -
          S.reconstructionFamily w h_bound α (K (xF : H₁))‖ ≤ ηTail ∧
      ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖ ≤ ηHead := by
  refine ⟨happrox, ?_, ?_⟩
  · -- The data-tail term is controlled by the operator norm and the chosen stage radius.
    calc
      ‖S.reconstructionFamily w h_bound α (g : H₂) -
          S.reconstructionFamily w h_bound α (K (xF : H₁))‖
          ≤ ‖S.reconstructionFamily w h_bound α‖ * ‖(g : H₂) - K (xF : H₁)‖ := by
            simpa only [dist_eq_norm] using
              (S.reconstructionFamily w h_bound α).dist_le_opNorm (g : H₂) (K (xF : H₁))
      _ ≤ ‖S.reconstructionFamily w h_bound α‖ * δ := by
            exact mul_le_mul_of_nonneg_left hdata (norm_nonneg _)
      _ ≤ ηTail := hnorm
  · -- The exact-data head term depends only on the bias multipliers over the active support.
    calc
      ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖
          ≤ B * (Finset.sum F fun j ↦ |S.rightBasis.repr xF j|) := by
            simpa using
              norm_finiteSupportError_le_sum
                S w h_bound α F xF hsupport B hB
      _ ≤ ηHead := hheadBudget

/-- The one-stage exact-data bounds also follow from the norm-based
finite-head estimate `norm_finiteSupportError_le`. -/
private theorem exactDataStageFromFiniteHeadBudgetNorm
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) {δ ηApprox ηTail ηHead : ℝ}
    (F : Finset S.Index) (xF : K.kerᗮ)
    (hsupport : ∀ j : S.Index, j ∉ F → S.rightBasis.repr xF j = 0)
    (B : ℝ) (hB0 : 0 ≤ B)
    (happrox :
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ ≤ ηApprox)
    (hdata : ‖(g : H₂) - K (xF : H₁)‖ ≤ δ)
    (hB : ∀ j ∈ F, |w α (S.singularValue j ^ 2) - 1| ≤ B)
    (hheadBudget : B * ‖(xF : H₁)‖ ≤ ηHead)
    (hnorm :
      ‖S.reconstructionFamily w h_bound α‖ * δ ≤ ηTail) :
    ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ ≤ ηApprox ∧
      ‖S.reconstructionFamily w h_bound α (g : H₂) -
          S.reconstructionFamily w h_bound α (K (xF : H₁))‖ ≤ ηTail ∧
      ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖ ≤ ηHead := by
  refine ⟨happrox, ?_, ?_⟩
  · -- The data-tail term is again controlled by the operator norm and the chosen radius `δ`.
    calc
      ‖S.reconstructionFamily w h_bound α (g : H₂) -
          S.reconstructionFamily w h_bound α (K (xF : H₁))‖
          ≤ ‖S.reconstructionFamily w h_bound α‖ * ‖(g : H₂) - K (xF : H₁)‖ := by
            simpa only [dist_eq_norm] using
              (S.reconstructionFamily w h_bound α).dist_le_opNorm (g : H₂) (K (xF : H₁))
      _ ≤ ‖S.reconstructionFamily w h_bound α‖ * δ := by
            exact mul_le_mul_of_nonneg_left hdata (norm_nonneg _)
      _ ≤ ηTail := hnorm
  · -- The head term now closes through the `l2`-norm estimate for the supported finite head.
    calc
      ‖S.reconstructionFamily w h_bound α (K (xF : H₁)) - (xF : H₁)‖
          ≤ B * ‖(xF : H₁)‖ := by
            simpa using
              norm_finiteSupportError_le
                S w h_bound α F xF hsupport B hB0 hB
      _ ≤ ηHead := hheadBudget

/-- For a fixed operator scale, one can choose a finite right-basis head
whose approximation error and exact-data tail error are both smaller than the normalized scale. -/
private theorem finiteHeadApproxForChosenOperatorScale
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset S.Index, ∃ xF : K.kerᗮ,
      (∀ j ∉ F, S.rightBasis.repr xF j = 0) ∧
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) - (xF : H₁)‖ ≤
        ε / (2 * (‖S.reconstructionFamily w h_bound α‖ + 1)) ∧
      ‖(g : H₂) - K (xF : H₁)‖ ≤
        ε / (2 * (‖S.reconstructionFamily w h_bound α‖ + 1)) := by
  have hden : 0 < 2 * (‖S.reconstructionFamily w h_bound α‖ + 1) := by
    -- The normalization scale is strictly positive because the operator norm is nonnegative.
    positivity
  have hη :
      0 < ε / (2 * (‖S.reconstructionFamily w h_bound α‖ + 1)) := by
    -- Dividing the positive tolerance by the positive normalization scale keeps it positive.
    exact div_pos hε hden
  -- Choose a finite singular head with both ambient and data errors below the normalized scale.
  exact
    exists_finitelySupported_rangeInverse_approx
      S g hη

/-- Finitely many singular-head bias factors can be made uniformly
small along `δ → 0⁺`. -/
theorem eventually_finiteSupportBias_le
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (F : Finset S.Index) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∀ j ∈ F, |w (αChoice δ) (S.singularValue j ^ 2) - 1| ≤ ε := by
  classical
  refine Finset.induction_on F ?_ ?_
  · -- The empty head has no coordinates to control.
    filter_upwards [self_mem_nhdsWithin] with δ hδ j hj
    simp at hj
  · intro j F hjF hF
    have hj :
        ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
          |w (αChoice δ) (S.singularValue j ^ 2) - 1| < ε := by
      have hcomp :
          Tendsto
            (fun δ : ℝ ↦ w (αChoice δ) (S.singularValue j ^ 2))
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
        -- Compose the parameter choice with the pointwise scalar convergence at the `j`-th mode.
        exact (h_pointwise (S.singularValue j) (S.singularValue_pos j)).comp h_choice
      have habs :
          Tendsto
            (fun δ : ℝ ↦ |w (αChoice δ) (S.singularValue j ^ 2) - 1|)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        -- Move to the absolute-value error, where an `ε`-ball is the desired bias bound.
        have hcont : Continuous fun x : ℝ ↦ |x - 1| := by
          continuity
        have habs0 : Tendsto (fun x : ℝ ↦ |x - 1|) (𝓝 1) (𝓝 (|1 - 1|)) :=
          hcont.continuousAt.tendsto
        simpa [Function.comp_def] using habs0.comp hcomp
      exact (tendsto_order.1 habs).2 ε hε
    filter_upwards [hj, hF] with δ hδj hδF k hk
    by_cases hkj : k = j
    · subst hkj
      exact hδj.le
    · exact hδF k (by simpa [Finset.mem_insert, hkj, hjF] using hk)

/-- Composing the finite-head bias eventuality with a concrete positive
sequence yields an eventual finite-head bias bound along that sequence. -/
theorem eventually_finiteSupportBias_le_along
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (F : Finset S.Index) {ε : ℝ} (hε : 0 < ε)
    (δSeq : ℕ → ℝ)
    (hδSeq : Tendsto δSeq atTop (nhdsWithin 0 (Set.Ioi 0))) :
    ∀ᶠ n in atTop, ∀ j ∈ F, |w (αChoice (δSeq n)) (S.singularValue j ^ 2) - 1| ≤ ε := by
  -- Compose the neighborhood-level finite-head bias control with the concrete positive sequence.
  exact hδSeq.eventually
    (eventually_finiteSupportBias_le S w lα αChoice h_choice h_pointwise F hε)

/-- A finite-head bias eventuality can be converted into a concrete
right-neighborhood interval `(0, u)`. -/
theorem exists_finiteSupportBias_radius
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (F : Finset S.Index) {ε : ℝ} (hε : 0 < ε) :
    ∃ u > 0, ∀ ⦃δ : ℝ⦄, δ ∈ Set.Ioo 0 u →
      ∀ j ∈ F, |w (αChoice δ) (S.singularValue j ^ 2) - 1| ≤ ε := by
  let U : Set ℝ :=
    {δ | ∀ j ∈ F, |w (αChoice δ) (S.singularValue j ^ 2) - 1| ≤ ε}
  have hU : U ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    -- Recast the eventual finite-head bias estimate as membership in a neighborhood set.
    change
      ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ j ∈ F, |w (αChoice δ) (S.singularValue j ^ 2) - 1| ≤ ε
    exact
      eventually_finiteSupportBias_le S w lα αChoice h_choice h_pointwise F hε
  rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hU with ⟨u, hu, hsubset⟩
  refine ⟨u, hu, ?_⟩
  intro δ hδ j hj
  exact hsubset hδ j hj

/-- Under `S.length = ⊤`, one can ask for the bias bound on the first
`N` canonical singular modes at once. -/
theorem exists_initialSegmentBias_radius
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (lα : Filter ι)
    (αChoice : ℝ → ι)
    (h_choice :
      Tendsto αChoice (nhdsWithin 0 (Set.Ioi 0)) lα)
    (h_pointwise :
      ∀ s : ℝ, 0 < s →
        Tendsto (fun α : ι ↦ w α (s ^ 2)) lα (𝓝 1))
    (h_length : S.length = ⊤) (N : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ u > 0, ∀ ⦃δ : ℝ⦄, δ ∈ Set.Ioo 0 u →
      ∀ i < N, |w (αChoice δ) (S.singularValue (S.natIndex h_length i) ^ 2) - 1| ≤ B := by
  let F : Finset S.Index := (Finset.range N).image (S.natIndex h_length)
  obtain ⟨u, hu, huBias⟩ :=
    exists_finiteSupportBias_radius S w lα αChoice h_choice h_pointwise F hB
  refine ⟨u, hu, ?_⟩
  intro δ hδ i hi
  have hiF : S.natIndex h_length i ∈ F := by
    refine Finset.mem_image.2 ?_
    exact ⟨i, Finset.mem_range.2 hi, rfl⟩
  -- Repackage the finite-head bias radius on the image set as an initial-segment statement.
  exact huBias hδ _ hiF

/-- The norm-based finite-head stage estimate specializes cleanly to
canonical initial segments. -/
private theorem exactDataStageFromInitialSegmentBudgetNorm
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (g : K.range) (α : ι) (h_length : S.length = ⊤) (N : ℕ)
    {δ ηApprox ηTail ηHead B : ℝ} (hB0 : 0 ≤ B)
    (happrox :
      ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ηApprox)
    (hdata :
      ‖(g : H₂) - K (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ δ)
    (hB :
      ∀ i < N,
        |w α (S.singularValue (S.natIndex h_length i) ^ 2) - 1| ≤ B)
    (hheadBudget :
      B * ‖(S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ηHead)
    (hnorm :
      ‖S.reconstructionFamily w h_bound α‖ * δ ≤ ηTail) :
    ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
        (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ηApprox ∧
      ‖S.reconstructionFamily w h_bound α (g : H₂) -
          S.reconstructionFamily w h_bound α
            (K (S.truncatedRangeInverse g h_length N : H₁))‖ ≤ ηTail ∧
      ‖S.reconstructionFamily w h_bound α
            (K (S.truncatedRangeInverse g h_length N : H₁)) -
          (S.truncatedRangeInverse g h_length N : H₁)‖ ≤ ηHead := by
  let F : Finset S.Index := (Finset.range N).image (S.natIndex h_length)
  let xN : K.kerᗮ := S.truncatedRangeInverse g h_length N
  have hsupport :
      ∀ j ∉ F, S.rightBasis.repr xN j = 0 := by
    -- The canonical initial segment is supported exactly on the first `N` `natIndex` modes.
    simpa [F, xN] using S.truncatedRangeInverse_support g h_length N
  have hBsupport :
      ∀ j ∈ F, |w α (S.singularValue j ^ 2) - 1| ≤ B := by
    intro j hj
    rcases Finset.mem_image.1 hj with ⟨i, hi, rfl⟩
    -- Repackage the initial-segment bias hypothesis on image coordinates as a supportwise bound.
    exact hB i (Finset.mem_range.1 hi)
  -- Invoke the generic finite-head stage theorem on the canonical initial segment.
  simpa [F, xN] using
    exactDataStageFromFiniteHeadBudgetNorm
      S w h_bound g α F xN hsupport B hB0 happrox hdata hBsupport hheadBudget hnorm

/-- If the spectral multipliers at `α` are bounded by `M`, reconstruction after
applying `K` to a kernel-orthogonal vector has norm at most `M` times the vector's norm. -/
theorem norm_reconstructionFamily_map_le
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (α : ι) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j : S.Index, |w α (S.singularValue j ^ 2)| ≤ M)
    (x : K.kerᗮ) :
    ‖S.reconstructionFamily w h_bound α (K (x : H₁))‖ ≤ M * ‖(x : H₁)‖ := by
  let e := S.rightBasis.repr
  let c : lp (fun _ : S.Index ↦ ℝ) 2 := e x
  have hmul : ∀ j : S.Index,
      ‖ContinuousLinearMap.mul ℝ ℝ (w α (S.singularValue j ^ 2))‖ ≤ M := by
    intro j
    rw [ContinuousLinearMap.opNorm_mul_apply]
    simpa [Real.norm_eq_abs] using hM j
  let D : lp (fun _ : S.Index ↦ ℝ) 2 →L[ℝ] lp (fun _ : S.Index ↦ ℝ) 2 :=
    lp.mapCLM 2 (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (w α (S.singularValue j ^ 2))) hM0 hmul
  let y : K.kerᗮ := e.symm (D c)
  have hdiag : HasSum
      (fun j : S.Index ↦ ((w α (S.singularValue j ^ 2) * c j) • (S.rightBasis j : H₁)))
      ((y : K.kerᗮ) : H₁) := by
    have hbase : HasSum (fun j : S.Index ↦ (D c j) • (S.rightBasis j : K.kerᗮ)) y := by
      -- Diagonal multiplier output expanded in the right Hilbert basis.
      simpa [e, y] using S.rightBasis.hasSum_repr_symm (D c)
    refine HasSum.congr_fun (hbase.mapL K.kerᗮ.subtypeL) ?_
    intro j
    apply congrArg (fun a : ℝ ↦ a • (S.rightBasis j : H₁))
    simp [D]
  have hfilter : HasSum
      (fun j : S.Index ↦ ((w α (S.singularValue j ^ 2) * c j) • (S.rightBasis j : H₁)))
      (S.reconstructionFamily w h_bound α (K (x : H₁))) := by
    have htail : HasSum (S.filterSeries (w α) (K (x : H₁)))
        (S.reconstructionFamily w h_bound α (K (x : H₁))) := by
      -- The filter series of `K x` converges to the reconstruction of `K x`.
      simpa [reconstructionFamily_apply] using
        (S.hasFilterRepresentation_reconstructionOperator (w α) (h_bound α)).hasSum (K (x : H₁))
    refine HasSum.congr_fun htail ?_
    intro j
    have hinner : inner ℝ (S.leftBasis j : H₂) (K (x : H₁)) =
        S.singularValue j * c j := by
      have h1 : inner ℝ (S.leftBasis j : H₂) (K (x : H₁)) =
          S.singularValue j * inner ℝ (S.rightBasis j : H₁) (x : H₁) :=
        S.inner_leftBasis_map_eq (x : H₁) j
      have h2 : inner ℝ (S.rightBasis j : H₁) (x : H₁) = c j := by
        change inner ℝ (S.rightBasis j : H₁) (x : H₁) = e x j
        rw [S.rightBasis.repr_apply_apply x j]
        simp
      rw [h1, h2]
    rw [filterSeries_apply, hinner]
    apply congrArg (fun a : ℝ ↦ a • (S.rightBasis j : H₁))
    have hs : S.singularValue j ≠ 0 := ne_of_gt (S.singularValue_pos j)
    field_simp
  have hEq : S.reconstructionFamily w h_bound α (K (x : H₁)) = ((y : K.kerᗮ) : H₁) :=
    hfilter.unique hdiag
  have hDnorm : ‖D‖ ≤ M :=
    lp.norm_mapCLM_le 2
      (fun j ↦ ContinuousLinearMap.mul ℝ ℝ (w α (S.singularValue j ^ 2))) hM0 hmul
  have hc : ‖c‖ = ‖(x : H₁)‖ := by
    simp [c, e]
  calc
    ‖S.reconstructionFamily w h_bound α (K (x : H₁))‖ = ‖((y : K.kerᗮ) : H₁)‖ := by rw [hEq]
    _ = ‖y‖ := rfl
    _ = ‖D c‖ := by simp [y]
    _ ≤ ‖D‖ * ‖c‖ := D.le_opNorm c
    _ ≤ M * ‖c‖ := mul_le_mul_of_nonneg_right hDnorm (norm_nonneg c)
    _ = M * ‖(x : H₁)‖ := by rw [hc]

/-- A uniform bound `M` on the filter (uniform in the parameter and in
the singular value) replaces the operator norm of the reconstruction family in the fixed-operator
transport between the exact datum and a canonical finite head. -/
theorem norm_reconstructionFamily_sub_truncatedRangeInverse_le
    (S : SingularSystem K) (w : ι → ℝ → ℝ)
    (h_bound : ∀ α, ∃ C ≥ 0, ∀ s > 0, |w α (s ^ 2) / s| ≤ C)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ α (s : ℝ), |w α (s ^ 2)| ≤ M)
    (g : K.range) (h_length : S.length = ⊤) (α : ι) (N : ℕ) :
    ‖S.reconstructionFamily w h_bound α (g : H₂) -
        S.reconstructionFamily w h_bound α
          (K (S.truncatedRangeInverse g h_length N : H₁))‖ ≤
      M * ‖(K.kerOrthogonalEquivRange.symm g : H₁) -
        (S.truncatedRangeInverse g h_length N : H₁)‖ := by
  let xN : K.kerᗮ := S.truncatedRangeInverse g h_length N
  let x : K.kerᗮ := K.kerOrthogonalEquivRange.symm g
  have hx : K (x : H₁) = (g : H₂) := by
    simpa only [K.kerOrthogonalRangeRestrict_apply, x] using
      congrArg (fun y : K.range ↦ (y : H₂)) (K.kerOrthogonalEquivRange_symm_apply g)
  simpa only [Submodule.coe_sub, map_sub, hx, xN] using
    S.norm_reconstructionFamily_map_le w h_bound α M hM0
      (fun j ↦ hM α (S.singularValue j)) (x - xN)

end ContinuousLinearMap.SingularSystem
