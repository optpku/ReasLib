/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.PosDef.SpectralForms
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kantorovich inequality for positive definite matrices

For a real positive definite matrix and a nonzero vector, the fourth power of the
Euclidean norm, divided by the product of the matrix and
inverse quadratic forms, is at least `4 m M / (m + M)^2`, where `m` and `M`
are the least and greatest eigenvalues. The proof bounds the reciprocal
function by its endpoint secant in spectral coordinates. The inequality
is stated for both coordinate functions and Euclidean vectors.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

namespace Matrix.PosDef

open scoped BigOperators

/-- On a positive interval `[lambdaMin, lambdaMax]`, the secant through the endpoint
values of the reciprocal function bounds that function from above. -/
private lemma one_div_le_endpoint_secant_of_mem_Icc
    {lambdaMin lambdaMax μ : ℝ}
    (hLambdaMinPos : 0 < lambdaMin)
    (hLambdaOrder : lambdaMin ≤ lambdaMax)
    (hμ : μ ∈ Set.Icc lambdaMin lambdaMax) :
    μ⁻¹ ≤ (lambdaMax + lambdaMin - μ) / (lambdaMax * lambdaMin) := by
  have hμPos : 0 < μ := lt_of_lt_of_le hLambdaMinPos hμ.1
  have hLambdaMaxPos : 0 < lambdaMax := lt_of_lt_of_le hLambdaMinPos hLambdaOrder
  have hSquare : 0 ≤ (μ - lambdaMin) * (lambdaMax - μ) :=
    mul_nonneg (sub_nonneg.mpr hμ.1) (sub_nonneg.mpr hμ.2)
  -- Clear the positive denominators using the endpoint product.
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hμPos (mul_pos hLambdaMaxPos hLambdaMinPos)).2
  nlinarith only [hSquare]

/-- The quadratic `a ↦ a * (lambdaMax + lambdaMin - a)` is bounded above by its
value at the midpoint of `[lambdaMin, lambdaMax]`. -/
private lemma quadratic_peak_bound_on_endpoint_interval
    {lambdaMin lambdaMax a : ℝ}
    (_ha : a ∈ Set.Icc lambdaMin lambdaMax) :
    a * (lambdaMax + lambdaMin - a) ≤ (lambdaMax + lambdaMin) ^ (2 : ℕ) / 4 := by
  have hSquare : 0 ≤ (2 * a - (lambdaMax + lambdaMin)) ^ (2 : ℕ) := sq_nonneg _
  -- Rewrite the peak bound as the nonnegativity of the centered square.
  nlinarith

variable {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)

/-- For a positive-definite real matrix `G` and a nonzero vector `x`, the Kantorovich
quotient of the fourth power of the Euclidean norm over the product of the quadratic forms
of `G` and `G⁻¹` is bounded below by `4 * lambdaMax * lambdaMin / (lambdaMax + lambdaMin)^2`,
where `lambdaMax` and `lambdaMin` are the greatest and least eigenvalues of `G`. -/
theorem kantorovichInequality
    (lambdaMax lambdaMin : ℝ)
    (hLambdaMax : IsGreatest (Set.range hG.isHermitian.eigenvalues) lambdaMax)
    (hLambdaMin : IsLeast (Set.range hG.isHermitian.eigenvalues) lambdaMin)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ x) ^ (2 : ℕ) /
        ((x ⬝ᵥ (G *ᵥ x)) * (x ⬝ᵥ (G⁻¹ *ᵥ x))) ≥
      ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ) := by
  obtain ⟨iMax, hiMax⟩ := hLambdaMax.1
  obtain ⟨iMin, hiMin⟩ := hLambdaMin.1
  have hUpperEig (i : Fin n) : hG.isHermitian.eigenvalues i ≤ lambdaMax :=
    hLambdaMax.2 (Set.mem_range_self i)
  have hLowerEig (i : Fin n) : lambdaMin ≤ hG.isHermitian.eigenvalues i :=
    hLambdaMin.2 (Set.mem_range_self i)
  have hLambdaMinPos : 0 < lambdaMin := by
    -- The least positive-definite eigenvalue remains positive.
    rw [← hiMin]
    exact hG.eigenvalues_pos iMin
  have hLambdaMaxPos : 0 < lambdaMax := by
    -- The greatest positive-definite eigenvalue remains positive.
    rw [← hiMax]
    exact hG.eigenvalues_pos iMax
  have hLambdaOrder : lambdaMin ≤ lambdaMax := by
    -- The least eigenvalue bounds the greatest one from below.
    rw [← hiMax]
    exact hLowerEig iMax
  have hQuad := quadratic_forms_in_eigenbasis (G := G) (hG := hG) x
  rcases hQuad with ⟨hxx, hGx, hGinvx⟩
  let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
  let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
  let S : ℝ := ∑ i, (y i)^2
  let ξ : Fin n → ℝ := fun i ↦ (y i)^2 / S
  let a : ℝ := ∑ i, hG.isHermitian.eigenvalues i * ξ i
  let b : ℝ := ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * ξ i
  have hxx_nonneg : 0 ≤ x ⬝ᵥ x := by
    simpa [dotProduct, pow_two] using
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i) : 0 ≤ ∑ i : Fin n, (x i)^2)
  have hxx_ne : x ⬝ᵥ x ≠ 0 := by
    intro hzero
    exact hx ((dotProduct_self_eq_zero).1 hzero)
  have hxx_pos : 0 < x ⬝ᵥ x := by
    exact lt_of_le_of_ne hxx_nonneg (Ne.symm hxx_ne)
  have hS_eq : x ⬝ᵥ x = S := by
    simpa [S, y, U] using hxx
  have hS_pos : 0 < S := by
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
    -- Clearing the common denominator `S` recovers the `G`-quadratic sum.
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
  have hGquad_pos : 0 < x ⬝ᵥ (G *ᵥ x) := by
    simpa using hG.dotProduct_mulVec_pos hx
  have hGinv_pos : 0 < x ⬝ᵥ (G⁻¹ *ᵥ x) := by
    simpa using hG.inv.dotProduct_mulVec_pos hx
  have ha_pos : 0 < a := by
    -- Divide the positive `G`-quadratic form by the positive scale `S`.
    rw [hGx, ← hSa] at hGquad_pos
    exact pos_of_mul_pos_right hGquad_pos hS_pos.le
  have hb_pos : 0 < b := by
    -- Divide the positive inverse quadratic form by the positive scale `S`.
    rw [hGinvx, ← hSb] at hGinv_pos
    exact pos_of_mul_pos_right hGinv_pos hS_pos.le
  have hEig_mem : ∀ i, hG.isHermitian.eigenvalues i ∈ Set.Icc lambdaMin lambdaMax := by
    intro i
    exact ⟨hLowerEig i, hUpperEig i⟩
  have ha_mem : a ∈ Set.Icc lambdaMin lambdaMax := by
    constructor
    · calc
        lambdaMin = lambdaMin * ∑ i, ξ i := by
          simp [hξ_sum]
        _ = ∑ i, lambdaMin * ξ i := by
          rw [Finset.mul_sum]
        _ ≤ ∑ i, hG.isHermitian.eigenvalues i * ξ i := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (hLowerEig i) (hξ_nonneg i)
        _ = a := by
          rfl
    · calc
        a = ∑ i, hG.isHermitian.eigenvalues i * ξ i := by
          rfl
        _ ≤ ∑ i, lambdaMax * ξ i := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (hUpperEig i) (hξ_nonneg i)
        _ = lambdaMax * ∑ i, ξ i := by
          rw [Finset.mul_sum]
        _ = lambdaMax := by
          simp [hξ_sum]
  have hsec :
      ∀ i, (hG.isHermitian.eigenvalues i)⁻¹ ≤
        (lambdaMax + lambdaMin - hG.isHermitian.eigenvalues i) / (lambdaMax * lambdaMin) := by
    intro i
    exact one_div_le_endpoint_secant_of_mem_Icc hLambdaMinPos hLambdaOrder (hEig_mem i)
  have hNumerator :
      ∑ i, (lambdaMax + lambdaMin - hG.isHermitian.eigenvalues i) * ξ i =
        lambdaMax + lambdaMin - a := by
    -- The weighted secant numerator collapses to the weighted average `a`.
    calc
      ∑ i, (lambdaMax + lambdaMin - hG.isHermitian.eigenvalues i) * ξ i =
          ∑ i, ((lambdaMax + lambdaMin) * ξ i -
            hG.isHermitian.eigenvalues i * ξ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (lambdaMax + lambdaMin) * ξ i -
            ∑ i, hG.isHermitian.eigenvalues i * ξ i := by
        rw [Finset.sum_sub_distrib]
      _ = (lambdaMax + lambdaMin) * ∑ i, ξ i -
            ∑ i, hG.isHermitian.eigenvalues i * ξ i := by
        rw [Finset.mul_sum]
      _ = lambdaMax + lambdaMin - a := by
        simp [a, hξ_sum]
  have hb_le : b ≤ (lambdaMax + lambdaMin - a) / (lambdaMax * lambdaMin) := by
    -- Sum the scalar secant bounds against the nonnegative weights `ξ`.
    calc
      b = ∑ i, (hG.isHermitian.eigenvalues i)⁻¹ * ξ i := by
        rfl
      _ ≤ ∑ i,
            ((lambdaMax + lambdaMin - hG.isHermitian.eigenvalues i) /
              (lambdaMax * lambdaMin)) * ξ i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hsec i) (hξ_nonneg i)
      _ = (∑ i,
            (lambdaMax + lambdaMin - hG.isHermitian.eigenvalues i) * ξ i) /
            (lambdaMax * lambdaMin) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (lambdaMax + lambdaMin - a) / (lambdaMax * lambdaMin) := by
        rw [hNumerator]
  have hDenBound :
      a * b ≤ (lambdaMax + lambdaMin) ^ (2 : ℕ) / (4 * lambdaMax * lambdaMin) := by
    -- Bound the denominator first by the secant estimate, then by the midpoint maximum.
    have htmp :
        a * b ≤ a * ((lambdaMax + lambdaMin - a) / (lambdaMax * lambdaMin)) := by
      exact mul_le_mul_of_nonneg_left hb_le ha_pos.le
    have hpeak := quadratic_peak_bound_on_endpoint_interval ha_mem
    have hden_pos : 0 < lambdaMax * lambdaMin := mul_pos hLambdaMaxPos hLambdaMinPos
    have hpeak' :
        a * ((lambdaMax + lambdaMin - a) / (lambdaMax * lambdaMin)) ≤
          (lambdaMax + lambdaMin) ^ (2 : ℕ) / (4 * lambdaMax * lambdaMin) := by
      have hmul := div_le_div_of_nonneg_right hpeak hden_pos.le
      simpa only [← mul_div_assoc, div_div, mul_assoc] using hmul
    exact htmp.trans hpeak'
  have hQuot :
      (x ⬝ᵥ x) ^ (2 : ℕ) /
          ((x ⬝ᵥ (G *ᵥ x)) * (x ⬝ᵥ (G⁻¹ *ᵥ x))) = 1 / (a * b) := by
    -- Once the three quadratic forms are written as `S`, `S a`, and `S b`, the quotient
    -- collapses exactly to `1 / (a * b)`.
    rw [hS_eq, hGx, hGinvx, ← hSa, ← hSb]
    field_simp [hS_ne, ha_pos.ne', hb_pos.ne']
  have hDenPos : 0 < a * b := mul_pos ha_pos hb_pos
  have hRecip :
      1 / ((lambdaMax + lambdaMin) ^ (2 : ℕ) / (4 * lambdaMax * lambdaMin)) ≤
        1 / (a * b) := by
    exact one_div_le_one_div_of_le hDenPos hDenBound
  have hConst :
      1 / ((lambdaMax + lambdaMin) ^ (2 : ℕ) / (4 * lambdaMax * lambdaMin)) =
        ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ) := by
    rw [one_div_div]
  rw [hQuot]
  rw [← hConst]
  exact hRecip

/-- The Kantorovich lower bound for a positive-definite real matrix with attained extreme
eigenvalues holds for every nonzero vector in Euclidean space. -/
theorem kantorovichInequality_euclidean
    {lambdaMax lambdaMin : ℝ}
    (hG : G.PosDef)
    (hLambdaMax : IsGreatest (Set.range (hG.isHermitian.eigenvalues)) lambdaMax)
    (hLambdaMin : IsLeast (Set.range (hG.isHermitian.eigenvalues)) lambdaMin)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    ((dotProduct g g) ^ (2 : ℕ)) /
        (dotProduct g (G.mulVec g) * dotProduct g (G⁻¹.mulVec g)) ≥
      ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ) := by
  exact kantorovichInequality G hG lambdaMax lambdaMin hLambdaMax hLambdaMin
    (x := g.ofLp) (fun h ↦ hg (WithLp.ofLp_injective 2 h))

end Matrix.PosDef
