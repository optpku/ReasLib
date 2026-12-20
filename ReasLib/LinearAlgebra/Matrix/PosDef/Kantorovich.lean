/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PosDef.SpectralForms
import ReasLib.Analysis.MeanInequalities

/-!
# The Kantorovich inequality for positive definite matrices

For a real positive definite matrix `G` and a nonzero vector `x`, the ratio
`(xᵀ x)^2 / ((xᵀ G x) * (xᵀ G⁻¹ x))` is bounded below by
`4 * lambdaMax * lambdaMin / (lambdaMax + lambdaMin)^2`, where `lambdaMax` and
`lambdaMin` are the greatest and least eigenvalues of `G`. The proof uses the
normalized squared coordinates of `x` in an orthonormal eigenbasis as weights
for the eigenvalues and their reciprocals.
-/

public section

open scoped Matrix BigOperators

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : Matrix ι ι ℝ} (hG : G.PosDef)

/-- The Kantorovich inequality for a real positive-definite matrix `G` with greatest
and least eigenvalues `lambdaMax` and `lambdaMin`. For nonzero `x`, the quotient
`(xᵀ x)^2 / ((xᵀ G x) * (xᵀ G⁻¹ x))` is at least
`4 * lambdaMax * lambdaMin / (lambdaMax + lambdaMin)^2`. -/
theorem kantorovich_inequality
    (lambdaMax lambdaMin : ℝ)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    (x : ι → ℝ) (hx : x ≠ 0) :
    (x ⬝ᵥ x) ^ (2 : ℕ) /
        ((x ⬝ᵥ (G *ᵥ x)) * (x ⬝ᵥ (G⁻¹ *ᵥ x))) ≥
      ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ) := by
  have hLambdaMinPos : 0 < lambdaMin := by
    obtain ⟨i, rfl⟩ := hLambdaMin.1
    exact hG.eigenvalues_pos i
  have hLambdaOrder : lambdaMin ≤ lambdaMax := hLambdaMin.2 hLambdaMax.1
  have hQuad := hG.quadratic_forms_in_eigenbasis x
  rcases hQuad with ⟨hxx, hGx, hGinvx⟩
  let U : Matrix.unitaryGroup ι ℝ := hG.isHermitian.eigenvectorUnitary
  let y : ι → ℝ := (star (U : Matrix ι ι ℝ)) *ᵥ x
  let S : ℝ := ∑ i, (y i)^2
  let ξ : ι → ℝ := fun i ↦ (y i)^2 / S
  let a : ℝ := ∑ i, hG.isHermitian.eigenvalues i * ξ i
  let b : ℝ := ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * ξ i
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simpa [dotProduct, pow_two] using
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i) : 0 ≤ ∑ i : ι, (x i)^2)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro hzero
    exact hx ((dotProduct_self_eq_zero).1 hzero)
  have hxx_pos : 0 < x ⬝ᵥ x := by
    exact lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hS_eq : x ⬝ᵥ x = S := by
    simpa [S, y, U] using hxx
  have hS_pos : 0 < S := by
    -- The coordinate energy `S` equals `x ⬝ x`.
    rw [← hS_eq]
    exact hxx_pos
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hξ_nonneg : ∀ i, 0 ≤ ξ i := by
    intro i
    exact div_nonneg (sq_nonneg (y i)) hS_pos.le
  have hξ_sum : ∑ i, ξ i = 1 := by
    -- Normalize the squared coordinates into a probability vector.
    calc
      ∑ i, ξ i = (∑ i, (y i)^2) / S := by
        simp [ξ, Finset.sum_div]
      _ = 1 := by
        simp [S, hS_ne]
  have hSa : S * a = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 := by
    -- Clearing the common denominator `S` recovers the original quadratic sum.
    calc
      S * a = S * ∑ i, hG.isHermitian.eigenvalues i * ξ i := by
        rfl
      _ = ∑ i, S * (hG.isHermitian.eigenvalues i * ξ i) := by
        rw [Finset.mul_sum]
      _ = ∑ i, hG.isHermitian.eigenvalues i * (y i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        unfold ξ
        field_simp [hS_ne]
  have hSb : S * b = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 := by
    -- The same denominator clearing works for the inverse quadratic form.
    calc
      S * b = S * ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * ξ i := by
        rfl
      _ = ∑ i, S * ((hG.isHermitian.eigenvalues i)⁻¹ * ξ i) := by
        rw [Finset.mul_sum]
      _ = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * (y i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        unfold ξ
        field_simp [hS_ne]
  have hGquad_pos : 0 < x ⬝ᵥ (G *ᵥ x) := hG.dotProduct_mulVec_pos hx
  have hGinv_pos : 0 < x ⬝ᵥ (G⁻¹ *ᵥ x) := by
    simpa using hG.inv.dotProduct_mulVec_pos hx
  have ha_pos : 0 < a := by
    -- Divide the positive `G`-quadratic form by the positive scale `S`.
    rw [hGx, ← hSa] at hGquad_pos
    exact pos_of_mul_pos_right hGquad_pos hS_pos.le
  have hb_pos : 0 < b := by
    -- Divide the positive `G⁻¹`-quadratic form by the positive scale `S`.
    rw [hGinvx, ← hSb] at hGinv_pos
    exact pos_of_mul_pos_right hGinv_pos hS_pos.le
  have hEig_mem : ∀ i, hG.isHermitian.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax :=
    fun i ↦ ⟨hLambdaMin.2 ⟨i, rfl⟩, hLambdaMax.2 ⟨i, rfl⟩⟩
  have hDenBound : a * b ≤ (lambdaMax + lambdaMin)^2 / (4 * lambdaMax * lambdaMin) :=
    Real.weighted_kantorovich_inequality hLambdaMinPos hLambdaOrder _ ξ hEig_mem
      hξ_nonneg hξ_sum
  have hQuot :
      (x ⬝ᵥ x) ^ (2 : ℕ) /
          ((x ⬝ᵥ (G *ᵥ x)) * (x ⬝ᵥ (G⁻¹ *ᵥ x))) = 1 / (a * b) := by
    -- Once the three quadratic forms are written as `S`, `S a`, and `S b`, the quotient collapses.
    rw [hS_eq, hGx, hGinvx, ← hSa, ← hSb]
    field_simp [hS_ne, ha_pos.ne', hb_pos.ne']
  have hDenPos : 0 < a * b := mul_pos ha_pos hb_pos
  have hRecip :
      1 / ((lambdaMax + lambdaMin) ^ (2 : ℕ) / (4 * lambdaMax * lambdaMin)) ≤
        1 / (a * b) := by
    exact one_div_le_one_div_of_le hDenPos hDenBound
  rw [hQuot]
  simpa only [one_div_div] using hRecip

end Matrix.PosDef
