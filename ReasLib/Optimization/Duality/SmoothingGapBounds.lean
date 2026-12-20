/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.Normed.Lp.Bilinear
public import ReasLib.Analysis.Matrix.OperatorNorm.Dual

/-!
# Explicit bounds for smoothing gaps

For the entropy prox estimates on finite real ℓ¹ spaces, a bilinear
pairing supremum or an induced ℓ¹-to-ℓ∞ norm can be evaluated using the
largest absolute entry in the canonical bases. Substituting this identity
gives entrywise bounds on the primal-dual gap. When the prox-value bounds
are at most one, the square root of their product drops out of the
corresponding bound involving the largest eigenvalue.

## References

* Yurii Nesterov, *Smooth minimization of non-smooth functions*, Section 4.
-/

public section

open InnerProductSpace
open scoped ENNReal SeminormOperatorNorm

namespace ReasLib.Optimization.Duality

/-- For a continuous bilinear map on finite real ℓ¹ spaces, the signed unit-sphere pairing
supremum equals both the supremum of the slice dual suprema and the supremum of the absolute
entries in the canonical bases. An assumed nonnegative gap bound with coefficient
`4 * sqrt (log n * log m) / (N + 1)` times the pairing supremum therefore holds with the same
coefficient times the entry supremum. The suprema are real suprema, with the empty supremum
equal to zero. -/
theorem entropyGapBound_maxAbsEntry_l1 (n m : ℕ)
    (A :
      (PiLp (1 : ENNReal) (fun _ : Fin n => ℝ)) →L[ℝ]
        ((PiLp (1 : ENNReal) (fun _ : Fin m => ℝ)) →L[ℝ] ℝ))
    (f : (PiLp (1 : ENNReal) (fun _ : Fin n => ℝ)) → ℝ)
    (φ : (PiLp (1 : ENNReal) (fun _ : Fin m => ℝ)) → ℝ)
    (xhat : PiLp (1 : ENNReal) (fun _ : Fin n => ℝ))
    (uhat : PiLp (1 : ENNReal) (fun _ : Fin m => ℝ)) (N : ℕ) :
    let A' := (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    let AEntry : Fin n → Fin m → ℝ :=
      fun i j =>
        A' (PiLp.basisFun 1 ℝ (Fin n) i)
          (PiLp.basisFun 1 ℝ (Fin m) j)
    let maxEntry : ℝ := sSup { r : ℝ | ∃ i j, r = |AEntry i j| }
    LinearMap.unitSpherePairingSup A' =
        sSup { r : ℝ |
          ∃ x : (PiLp (1 : ENNReal) (fun _ : Fin n => ℝ)), ‖x‖ = 1 ∧ r = Module.Dual.unitSphereSup (A' x) } ∧
      LinearMap.unitSpherePairingSup A' = maxEntry ∧
      ((0 ≤ f xhat - φ uhat ∧
            f xhat - φ uhat ≤
              (4 * Real.sqrt (Real.log (n : ℝ) * Real.log (m : ℝ)) / ((N : ℝ) + 1)) *
                LinearMap.unitSpherePairingSup A') →
          0 ≤ f xhat - φ uhat ∧
            f xhat - φ uhat ≤
              (4 * Real.sqrt (Real.log (n : ℝ) * Real.log (m : ℝ)) / ((N : ℝ) + 1)) *
                maxEntry) := by
  intro A' AEntry maxEntry
  have hmax : LinearMap.unitSpherePairingSup A' = maxEntry :=
    ContinuousLinearMap.unitSpherePairingSup_eq_maxAbsEntry_l1 n m A
  refine ⟨ContinuousLinearMap.unitSpherePairingSup_eq_sSup_dualSphereSup A, hmax, ?_⟩
  intro hgap
  rw [hmax] at hgap
  exact hgap

/-- If both prox-value bounds lie in `[0, 1]` and the nonnegative factor `op` equals
`sqrt lambdaMax`, a gap bounded by `4 * op / (N + 1) * sqrt (D1 * D2)` is at most
`4 * sqrt lambdaMax / (N + 1)`. -/
theorem gap_le_sqrt_of_proxBounds_le_one {gap op lambdaMax D1 D2 : ℝ} (N : ℕ)
    (hop : op = Real.sqrt lambdaMax) (hop_nonneg : 0 ≤ op) (hD1_0 : 0 ≤ D1) (hD1_1 : D1 ≤ 1)
    (hD2_0 : 0 ≤ D2) (hD2_1 : D2 ≤ 1)
    (hgap : gap ≤ (4 * op) / ((N : ℝ) + 1) * Real.sqrt (D1 * D2)) :
    gap ≤ (4 * Real.sqrt lambdaMax) / ((N : ℝ) + 1) := by
  have hsqrt : Real.sqrt (D1 * D2) ≤ 1 :=
    Real.sqrt_le_one.2 ((mul_le_of_le_one_left hD2_0 hD1_1).trans hD2_1)
  have hfac : 0 ≤ (4 * op) / ((N : ℝ) + 1) := by positivity
  calc
    gap ≤ (4 * op) / ((N : ℝ) + 1) * Real.sqrt (D1 * D2) := hgap
    _ ≤ (4 * op) / ((N : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hsqrt hfac
    _ = (4 * Real.sqrt lambdaMax) / ((N : ℝ) + 1) := by rw [mul_one, hop]

universe u v

/-- A nonnegative objective gap bounded by the induced ℓ₁-to-ℓ∞ norm times the
entropy-distance coefficient `4 * sqrt (log n * log m) / sqrt (N * (N + 1))` is bounded
by the same coefficient times the largest absolute matrix entry. -/
theorem entropyGap_mem_Icc_of_l1_norm_bound {m n : ℕ+}
    {X : Type u} {U : Type v}
    (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ)
    (f : X → ℝ) (φ : U → ℝ) (xHat : X) (uHat : U) (N : ℕ+)
    (hnonneg : 0 ≤ f xHat - φ uHat)
    (hgap_le :
      f xHat - φ uHat ≤
        ((4 * Real.sqrt (Real.log (n : ℝ) * Real.log (m : ℝ))) /
            Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          ‖(toDual ℝ (EuclideanSpace ℝ (Fin (m : ℕ)))).toLinearMap.comp A.toEuclideanLin‖[
            EuclideanSpace.l1Seminorm (n : ℕ) ⇀ EuclideanSpace.l1Seminorm (m : ℕ),*]) :
    f xHat - φ uHat ∈
      Set.Icc 0
        (((4 * Real.sqrt (Real.log (n : ℝ) * Real.log (m : ℝ))) /
            Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) *
          ↑((Finset.univ : Finset (Fin (m : ℕ))).sup fun j ↦
            (Finset.univ : Finset (Fin (n : ℕ))).sup fun i ↦ Real.nnabs (A j i))) := by
  rw [Matrix.l1ToLinfty_operatorNorm_eq_maxAbsEntry (m := m) (n := n) A] at hgap_le
  exact ⟨hnonneg, hgap_le⟩

end ReasLib.Optimization.Duality
