/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import ReasLib.Analysis.Normed.Operator.Bilinear

/-!
# Bilinear forms on finite ℓ¹ spaces

For a real bilinear form on two finite ℓ¹ coordinate spaces, the supremum of
its signed values over pairs of unit vectors equals the largest absolute
matrix entry in the coordinate bases. If either coordinate space has dimension
zero, both suprema are zero.
-/

public section

open scoped BigOperators

namespace ContinuousLinearMap

/-- On two finite real ℓ¹ coordinate spaces, the signed unit-sphere pairing supremum of
a continuous bilinear map equals the supremum of the absolute values of its entries in the
canonical bases. Both suprema are zero if either dimension is zero. -/
theorem unitSpherePairingSup_eq_maxAbsEntry_l1 (n m : ℕ)
    (A : (PiLp 1 (fun _ : Fin n => ℝ)) →L[ℝ] ((PiLp 1 (fun _ : Fin m => ℝ)) →L[ℝ] ℝ)) :
    let A' := (ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap
    let AEntry : Fin n → Fin m → ℝ := fun i j =>
      A' (PiLp.basisFun 1 ℝ (Fin n) i) (PiLp.basisFun 1 ℝ (Fin m) j)
    let maxEntry : ℝ := sSup {r : ℝ | ∃ i j, r = |AEntry i j|}
    LinearMap.unitSpherePairingSup A' = maxEntry := by
  intro A' AEntry maxEntry
  change sSup {r : ℝ | ∃ x, ∃ u, ‖x‖ = 1 ∧ ‖u‖ = 1 ∧ r = A x u} = maxEntry
  rw [A.sSup_unitSpherePairing_eq_norm]
  let S : Set ℝ := {r | ∃ i j, r = |AEntry i j|}
  change ‖A‖ = sSup S
  have basis_norm {k : ℕ} (i : Fin k) : ‖PiLp.basisFun 1 ℝ (Fin k) i‖ = 1 := by
    simp only [PiLp.basisFun_apply, PiLp.norm_single, norm_one]
  have entry_le_norm (i : Fin n) (j : Fin m) : |AEntry i j| ≤ ‖A‖ := by
    change |A (PiLp.basisFun 1 ℝ (Fin n) i) (PiLp.basisFun 1 ℝ (Fin m) j)| ≤ ‖A‖
    simpa only [basis_norm, mul_one, Real.norm_eq_abs] using
      A.le_opNorm₂ (PiLp.basisFun 1 ℝ (Fin n) i) (PiLp.basisFun 1 ℝ (Fin m) j)
  have entry_bound : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro _ ⟨i, j, rfl⟩
    exact entry_le_norm i j
  have entry_le_sup (i : Fin n) (j : Fin m) : |AEntry i j| ≤ sSup S :=
    le_csSup ⟨‖A‖, entry_bound⟩ ⟨i, j, rfl⟩
  have sup_nonneg : 0 ≤ sSup S := by
    rcases S.eq_empty_or_nonempty with hS | ⟨r, i, j, rfl⟩
    · rw [hS, Real.sSup_empty]
    · exact (abs_nonneg _).trans (entry_le_sup i j)
  have apply_bound {k : ℕ} (f : PiLp 1 (fun _ : Fin k => ℝ) →L[ℝ] ℝ) (C : ℝ)
      (hC : ∀ i, |f (PiLp.basisFun 1 ℝ (Fin k) i)| ≤ C)
      (x : PiLp 1 (fun _ : Fin k => ℝ)) : |f x| ≤ ‖x‖ * C := by
    let e := PiLp.basisFun 1 ℝ (Fin k)
    have hx : (∑ i, (x.ofLp i) • e i) = x := by
      simpa only [e, PiLp.basisFun_repr] using e.sum_repr x
    calc
      |f x| = |∑ i, (x.ofLp i) * f (e i)| := by
        conv_lhs => rw [← hx]
        simp only [map_sum, map_smul, smul_eq_mul]
      _ ≤ ∑ i, |(x.ofLp i) * f (e i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x.ofLp i| * C := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC i) (abs_nonneg _)
      _ = ‖x‖ * C := by rw [← Finset.sum_mul, PiLp.norm_eq_of_L1]; simp only [Real.norm_eq_abs]
  refine le_antisymm (A.opNorm_le_bound₂ sup_nonneg ?_) (Real.sSup_le entry_bound (norm_nonneg A))
  intro x u
  have h (i : Fin n) : |A.flip u (PiLp.basisFun 1 ℝ (Fin n) i)| ≤ ‖u‖ * sSup S := by
    rw [ContinuousLinearMap.flip_apply]
    exact apply_bound (A (PiLp.basisFun 1 ℝ (Fin n) i)) (sSup S) (entry_le_sup i) u
  calc
    ‖A x u‖ = |A.flip u x| := by rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
    _ ≤ ‖x‖ * (‖u‖ * sSup S) := apply_bound (A.flip u) _ h x
    _ = sSup S * ‖x‖ * ‖u‖ := by ac_rfl

end ContinuousLinearMap
