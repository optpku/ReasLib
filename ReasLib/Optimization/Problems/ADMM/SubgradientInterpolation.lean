/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.ADMM.MatrixProblem
import Mathlib.Tactic.Linarith

/-!
# Interpolation of subgradient data

Given sequences of points, candidate subgradients, and real objective heights,
`GraphData` requires the pairwise supporting-plane inequalities and bounds at
the origin. The supremum of the recorded affine supports and the zero plane
interpolates the heights and realizes the prescribed subgradients, including
zero at the origin. Scaling the points and normals by a common scalar scales
the heights by its square.
-/

@[expose] public section

namespace ADMM.UnitCircle.Supply

/-- Finite-valued graph interpolation data consisting of nonnegative real heights
with origin bounds and pairwise convex support inequalities. -/
structure GraphData {m : ℕ} (x g : ℕ → Fin m → ℝ) where
  /-- The real height at each recorded point. -/
  value : ℕ → ℝ
  /-- Every recorded height is nonnegative. -/
  nonneg : ∀ k, 0 ≤ value k
  /-- Each height is bounded above by the pairing of its point and normal. -/
  origin_upper : ∀ k, value k ≤ dotProduct (g k) (x k)
  /-- Each recorded plane lies below the height at every other recorded point. -/
  support : ∀ i j, value i - value j ≤ dotProduct (g i) (x i - x j)

/-- A common scalar scaling preserves all graph support inequalities, with
squared scaling of the potentials. -/
noncomputable def GraphData.scale {m : ℕ} {x g : ℕ → Fin m → ℝ}
    (D : GraphData x g) (a : ℝ) :
    GraphData (fun k ↦ a • x k) (fun k ↦ a • g k) where
  value k := a ^ 2 * D.value k
  nonneg k := mul_nonneg (sq_nonneg a) (D.nonneg k)
  origin_upper k := by
    have h := mul_le_mul_of_nonneg_left (D.origin_upper k) (sq_nonneg a)
    simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two, mul_assoc] using h
  support i j := by
    have h := mul_le_mul_of_nonneg_left (D.support i j) (sq_nonneg a)
    simp only [dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h ⊢
    nlinarith

/-- The supremum of the recorded supporting planes and the zero plane. Its
values at every recorded graph point are fixed by the interpolation data. -/
noncomputable def supportObjective {m : ℕ} {x g : ℕ → Fin m → ℝ}
    (D : GraphData x g) (z : Fin m → ℝ) : EReal :=
  ⨆ i : Option ℕ, match i with
    | none => (0 : EReal)
    | some k => ((D.value k + dotProduct (g k) (z - x k) : ℝ) : EReal)

/-- The supporting-plane supremum attains the recorded height at each graph point. -/
lemma supportObjective_value {m : ℕ} {x g : ℕ → Fin m → ℝ}
    (D : GraphData x g) (k : ℕ) : supportObjective D (x k) = (D.value k : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    cases i with
    | none =>
      change (0 : EReal) ≤ (D.value k : EReal)
      exact_mod_cast D.nonneg k
    | some i =>
      have h := D.support i k
      simp only [dotProduct_sub] at h ⊢
      apply EReal.coe_le_coe_iff.mpr
      linarith
  · have h := le_iSup (fun i : Option ℕ ↦ match i with
        | none => (0 : EReal)
        | some i => ((D.value i + dotProduct (g i) (x k - x i) : ℝ) : EReal))
        (some k)
    simpa only [supportObjective, sub_self, dotProduct_zero, add_zero] using h

/-- The supporting-plane supremum is zero at the origin. -/
lemma supportObjective_zero {m : ℕ} {x g : ℕ → Fin m → ℝ}
    (D : GraphData x g) : supportObjective D 0 = 0 := by
  apply le_antisymm
  · apply iSup_le
    intro i
    cases i with
    | none => exact le_rfl
    | some i =>
      have h := D.origin_upper i
      simp only [zero_sub, dotProduct_neg]
      exact_mod_cast (show D.value i + -(dotProduct (g i) (x i)) ≤ 0 by linarith)
  · exact le_iSup (fun i : Option ℕ ↦ match i with
      | none => (0 : EReal)
      | some i => ((D.value i + dotProduct (g i) (0 - x i) : ℝ) : EReal)) none

/-- The zero vector is a subgradient of the interpolating supremum at the origin. -/
theorem supportObjective_zero_graph {m : ℕ} {x g : ℕ → Fin m → ℝ}
    (D : GraphData x g) : IsSubgradientAt (supportObjective D) 0 0 := by
  refine ⟨0, supportObjective_zero D, ?_⟩
  intro z
  rw [supportObjective_zero]
  simp only [zero_dotProduct, EReal.coe_zero, add_zero]
  exact le_iSup (fun i : Option ℕ ↦ match i with
    | none => (0 : EReal)
    | some i => ((D.value i + dotProduct (g i) (z - x i) : ℝ) : EReal)) none

/-- The normal of each recorded supporting plane is a subgradient of the supremum
at the corresponding recorded point. -/
theorem supportObjective_graph {m : ℕ} {x g : ℕ → Fin m → ℝ}
    (D : GraphData x g) (k : ℕ) : IsSubgradientAt (supportObjective D) (g k) (x k) := by
  refine ⟨D.value k, supportObjective_value D k, ?_⟩
  intro z
  rw [supportObjective_value, ← EReal.coe_add]
  exact le_iSup (fun i : Option ℕ ↦ match i with
    | none => (0 : EReal)
    | some i => ((D.value i + dotProduct (g i) (z - x i) : ℝ) : EReal)) (some k)

end ADMM.UnitCircle.Supply
